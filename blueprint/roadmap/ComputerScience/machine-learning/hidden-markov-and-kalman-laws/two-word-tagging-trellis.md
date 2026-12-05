# A two-word tagging trellis

The two words *birds watch* can be scored without knowing their tags. Summing a trellis gives the probability of the words. Maximizing through the same trellis gives the joint probability of the words and one tag path. Neither number tells us how often the tagger is right.

## Specify the experiment

Use the invented vocabulary $x=\text{birds}$, $y=\text{watch}$ and tags $A$ (noun), $B$ (verb). Case is folded, punctuation is omitted, and length is fixed at two words: no end-state factor. The initial probabilities in tag order $(A,B)$ are $(0.6,0.4)$. The parameters are stipulated, not estimated from any sentence in the exercise.

| Current tag | Next $A$ | Next $B$ | Emit $x$ | Emit $y$ |
| --- | ---: | ---: | ---: | ---: |
| $A$ | 0.7 | 0.3 | 0.75 | 0.25 |
| $B$ | 0.2 | 0.8 | 0.25 | 0.75 |

Each transition row and each emission row separately sums to one. These are [normalized HMM weights](observation-likelihood-normalization-for-hidden/normalized.md). The hidden tags form a first-order Markov chain: given the last tag, earlier tags supply no further information for the next transition. Conditional on the tag path, emissions are independent, with each word's distribution depending only on its own tag. These are modeling assumptions, not facts about English. They give the path weight $\pi_i b_i(x)a_{ij}b_j(y)$ for a path $(i,j)$ and words $(x,y)$.

## List the paths before filling the table

| Hidden path | Factors for *birds watch* | Joint probability |
| --- | --- | ---: |
| $A,A$ | $0.6(0.75)(0.7)(0.25)$ | $63/800$ |
| $A,B$ | $0.6(0.75)(0.3)(0.75)$ | $81/800$ |
| $B,A$ | $0.4(0.25)(0.2)(0.25)$ | $4/800$ |
| $B,B$ | $0.4(0.25)(0.8)(0.75)$ | $48/800$ |

Start both tables with $\pi_j b_j(x)$: the entries are $9/20$ and $1/10$. In the [forward recursion](../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md), multiply each previous entry by the transition to $j$, **sum** the incoming products, then multiply by $b_j(y)$. The new $A$ cell is $(63+4)/800=67/800$; the $B$ cell is $(81+48)/800=129/800$. Summing the final row gives $196/800=49/200$. Grouping paths by their final tag loses no mass: this is the [likelihood as a sum of joint weights](observation-likelihood-normalization-for-hidden/likelihood-eq-sum-joint-prob.md).

For [Viterbi decoding](../probabilistic-graphical-models/hidden-markov-models/path-prob-le-viterbi-path.md), take the **maximum** instead of the sum and keep the winning predecessor for each cell. The final cells are $63/800$ and $81/800$, both from $A$. The larger cell ends at $B$, so its backpointer returns $A,B$. The joint probability of this path and the words is $81/800$; its posterior probability **given** the words is $(81/800)/(49/200)=81/196$. It wins without having even half the posterior mass. In contrast, if only one path had positive weight, the best-path joint and the marginal would coincide.

## Turn the words around: a held-out prediction

Keep the model, vocabulary and decoder fixed. The separate test sentence is the imperative *Watch birds!*; the gold tags, from this intended reading, are verb–noun ($B,A$). Hide the gold labels while decoding. The input is now $y,x$: the four joint weights in the same path order are $63/800$, $9/800$, $36/800$ and $48/800$. The decoder therefore predicts $A,A$.

One of two aligned tags matches: token accuracy is $1/2$; exact-sentence accuracy is $0/1$. There is one correct noun and one verb predicted as a noun. *Watch* alone emits more readily from $B$, but the $A$ start and the $A\to A$ transition together favor the all-noun path over $B\to A$. This is a specific diagnosis, not an estimate of the tagger's accuracy on English.

The same **unlabeled** test input has likelihood $156/800=39/200$ and [per-token perplexity](../supervised-learning/cross-entropy-loss/held-out-token-perplexity.md) $\sqrt{200/39}$. Changing the reference tag of *watch* would change the measured accuracy without changing either intrinsic score. Do not tune the transition probabilities on this mistake and then report accuracy on the same test as fresh evidence.

## Sources

- L. R. Rabiner, [*A Tutorial on Hidden Markov Models and Selected Applications in Speech Recognition*, §§II.B–C and III.A–B](https://www.cs.cmu.edu/~cga/behavior/rabiner1.pdf): discrete model, observation probability and best single state sequence.
- D. Jurafsky and J. H. Martin, [*Speech and Language Processing*, January 2026 draft, Appendix A, §§A.2–A.4](https://web.stanford.edu/~jurafsky/slp3/old_jan26/A.pdf): independence assumptions, forward sum and Viterbi backpointers. The words, weights and hand calculations above are an exercise, not measurements from these sources.
- S. Bird, E. Klein and E. Loper, [*Natural Language Processing with Python*, chapter 5, §§4.4, 5.2 and 5.7](https://www.nltk.org/book/ch05.html): separating training and testing, and comparing gold with predicted tags to diagnose errors.

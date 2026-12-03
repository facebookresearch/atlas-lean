# Two passages, two tokenizations, two ways to pool

When two nonempty corpora use the same word-counting policy, pooling their token positions weights each corpus frequency by its number of tokens. Giving the two corpora equal weight answers a different question. Changing the tokenization can change both the number of hits and the weights.

## Freeze the text

Use only the quoted text below, not the surrounding narration. These are two small **written** corpora from Lewis Carroll's *Alice’s Adventures in Wonderland*, not recordings of two speakers. The target is the form *do*, not its lemma or all negations.

- **A**, Chapter I, Alice's repeated question: “Do cats eat bats? Do cats eat bats?”
- **B**, Chapter III, one sentence from the Eaglet: “I don’t know the meaning of half those long words, and, what’s more, I don’t believe you do either!”

Lowercase both passages and discard surrounding punctuation; keep internal apostrophes. The **surface** policy otherwise uses spaces for boundaries. The **split** policy does exactly the same, then replaces each *don’t* with *do | n’t* and *what’s* with *what | ’s*. These are all the contracted forms in these passages. Never count a contracted surface occurrence in addition to its parts.

## Count before pooling

Write each position and circle the ones labeled *do*. A is two copies of *do | cats | eat | bats* under either policy. In B the one freestanding *do* matches in both policies. The two occurrences of *don’t* each add one position and one hit when split; *what’s* adds a position but no hit.

| Policy | A: hits / positions | B: hits / positions | Pooled positions | Equal corpus weights |
| --- | --- | --- | --- | --- |
| Surface | 2/8 | 1/19 | 3/27 = 1/9 | 23/152 |
| Split | 2/8 | 3/22 | 5/30 = 1/6 | 17/88 |

To derive the two right-hand columns, let $c_i$ be the hit count, $N_i>0$ the number of positions in corpus $i$, and $f_i=c_i/N_i$. Retain every position from each corpus with its original multiplicity. Adding the counts and substituting $c_i=N_i f_i$ gives

$$
f_{\mathrm{pool}}=\frac{c_A+c_B}{N_A+N_B}=\frac{N_A f_A+N_B f_B}{N_A+N_B}.
$$

This is the probability that a uniform draw from **all positions** is a hit. Instead choose a corpus with probability one half, then one of its positions uniformly. The frequency is $(f_A+f_B)/2$: for surface forms this is $(2/8+1/19)/2=23/152$. A token in the short passage now receives more weight than a token in the long passage. No random sampling of English was used to obtain the passages; these draws describe the two calculations on the fixed data, not how Carroll wrote or how speakers use English.

## Check your interpretation

Compare the rows **within one column** to see what segmentation changes at that weighting. Compare the two right-hand columns **within one row** to see what weighting changes at that segmentation. Is the increase from splitting equally large in both columns? If B were empty, the equal-corpus experiment would have no B position to draw, even though pooling positions would still give A's frequency. For a claim about conversation rather than these excerpts, identify a [sampling frame](corpus-sampling-frame.md) for spoken material and say how you would select from it. More repetitions of Alice's question cannot supply that evidence.

## Depends on

- [Relative frequency of a word form](word-form-frequency.md)
- [Weighted mean](../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)

## Proof depends on

- [Relative frequency of a word form](word-form-frequency.md)
- [Weighted mean](../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)

## Sources

- L. Carroll, [*Alice’s Adventures in Wonderland*, Chapters I and III](https://www.gutenberg.org/cache/epub/11/pg11-images.html), “Down the Rabbit-Hole” and “A Caucus-Race and a Long Tale”: the two quoted spans are the complete inputs, not corpus estimates reported by the author.
- K. Davis Ross, [*An Introduction to Probability and Simulation*, “Law of total probability”](https://bookdown.org/kevin_davisross/probsim-book/lawtotalprob.html), formula following Example 3.3: weight the within-corpus probabilities by the probabilities of selecting the corpora.
- Penn State STAT 200, [§9.1.2, “Hypothesis Testing”](https://online.stat.psu.edu/stat200/book/export/html/196), formula labeled “Pooled Estimate of p.” Only its arithmetic is used here, not its two-sample hypothesis test.
- Universal Dependencies, [English guidelines, release 2.17, “Tokenization and Word Segmentation”](https://github.com/UniversalDependencies/docs/blob/f04761d9f637002a8313c8300bf86a0c72690767/_en/index.md#L11-L19), negative and auxiliary clitics; the two policies above specify exactly what to do on these inputs.

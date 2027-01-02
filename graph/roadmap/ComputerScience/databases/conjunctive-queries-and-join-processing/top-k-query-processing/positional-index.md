# Positional index

Let a corpus consist of documents numbered $1, \dots, N$, where document $d$ is a finite sequence
$(w_{d,1}, \dots, w_{d,L_d})$ of terms, $L_d \ge 0$; the index $p$ of the token $w_{d,p}$ is its position in $d$. For a
term $t$ and a document $d$, let $P_d(t)$ be the strictly increasing list of the positions $p$ with $w_{d,p} = t$. The
positional postings of $t$ is the list of the pairs $(d, P_d(t))$ over the documents $d$ in which $t$ occurs, that is
with $P_d(t)$ nonempty, in increasing order of $d$; its document list is the list of these $d$. The positional index of
the corpus maps each term to its positional postings. The list has one entry per matching document. The number of
positions of $t$, or equivalently the number of occurrences of $t$ in the corpus, is the sum of the lengths of the
position lists, $\sum_{d=1}^{N} \lvert P_d(t) \rvert$.

The index uses decidable equality on terms. Document numbers and token positions are one more than their
zero-based indices in the term-list collection. A term absent from the corpus has empty postings and length zero,
including when $N = 0$.

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, authors' online edition, Section 2.4.2 (positional indexes: for each term, postings of the form document number followed by the positions of the term in that document, each position a token index in the document), <https://nlp.stanford.edu/IR-book/html/htmledition/positional-indexes-1.html>.

# Exchanging tails around a shared factor breaks identifiability

Let
`X : Fin M → Fin N → α` be a collection of words, let $m \ne m'$ be two of its words, let $L$ be a
read length and let $j$ be a start. Suppose that `X m` and `X m'` agree at every position $t$ with
$j \le t < j + L$ (so $X^m = a w b$ and $X^{m'} = c w d$ with $|a| = |c| = j$ and $|w| = L$), that
they differ at some position $t < j$ ($a \ne c$), and that they differ at some position
$t \ge j + L$ ($b \ne d$). Then `X` is not identifiable from its length-$L$ reads.

## Sources

- Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*, arXiv:2201.05029 (2022), Lemma 3.4 and Figure 2.

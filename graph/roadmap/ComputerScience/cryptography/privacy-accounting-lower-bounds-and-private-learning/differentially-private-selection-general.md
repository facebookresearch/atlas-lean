# Generalization in expectation of differentially private selection

Let `P` be a
probability distribution on `𝒳`, let the data set `S` consist of `n > 0` independent samples
from `P`, and let the analyst's algorithm `A`, a Markov kernel from data sets to a space `Q`
of queries `φ q : 𝒳 → [0, 1]`, be `(ε, δ)`-differentially private for data sets differing in
one element, with `0 ≤ ε` and `δ ≠ ⊤`. Then the empirical mean of the selected query is close
to its population mean in expectation, over both `S` and the randomness of `A`:
`|E[(1/n) ∑ i, φ q (S i)] - E[E_P[φ q]]| ≤ e^ε - 1 + δ` (C. Dwork, V. Feldman, M. Hardt,
T. Pitassi, O. Reingold and A. Roth, *Preserving Statistical Validity in Adaptive Data
Analysis*, STOC 2015, arXiv:1411.2664; R. Bassily, K. Nissim, A. Smith, T. Steinke,
U. Stemmer and J. Ullman, *Algorithmic Stability for Adaptive Data Analysis*, STOC 2016,
arXiv:1511.02513). Dwork et al. work over a discrete universe (arXiv:1411.2664v3, §2, with
the bound in §2.1, Corollary 7) and Bassily et al. over a finite universe (arXiv:1511.02513v1,
§1.1, with the bound in §3.1, Lemma 3.1); an arbitrary measurable space `𝒳` is this
formalization's extension. Taking the queries from a measurable space `Q`, with `φ` jointly
measurable, is also this formalization's choice; the sources let the algorithm output any
function from `𝒳` to `[0, 1]`.

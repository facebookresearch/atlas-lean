# Ascertainment probability with unrecorded discovery depth

**Lemma (Nielsen, Hubisz and Clark, Theory and Methods, Case 2, Equation 5).** Let $X$ be the derived count in a final sample of $n\ge 2$ chromosome copies. Before ascertainment, the unrecorded discovery depth $D$ is independent of $X$ and has probability mass function $f$ on $\{1,\ldots,d_{\max}\}$, where $d_{\max}$ is an integer with $1\le d_{\max}\le n$. At depth $d$, the discovery panel is a uniform subset of $d$ copies of the final sample. Let $A$ be the event that the panel contains both allelic types. For $1\le d\le d_{\max}$ and $1\le x\le n-1$, define the fixed-depth retention weight by

$$a_d(x)=1-\frac{\binom{x}{d}+\binom{n-x}{d}}{\binom{n}{d}},$$

with $\binom{j}{d}=0$ for $j<d$, so $a_1(x)=0$. For each $x\in\{1,\ldots,n-1\}$ with $\Pr(X=x)>0$,

$$\Pr(A\mid X=x)=\sum_{d=1}^{d_{\max}} f(d)a_d(x).$$

The weights $f(d)$ come from the depth distribution before discovery, not from the depth distribution among retained loci (Case 2, discussion of Figure 2).

## Depends on

- [Ascertainment conditioning in site-frequency likelihoods](ascertainment-conditioning.md)

## Sources

- R. Nielsen, M. J. Hubisz and A. G. Clark, *Reconstituting the frequency spectrum of ascertained single-nucleotide polymorphism data*, Genetics 168 (2004), 2373–2382, Theory and Methods, Case 1, Equation 2, and Case 2, Equation 5 and discussion of Figure 2. <https://doi.org/10.1534/genetics.104.031039>

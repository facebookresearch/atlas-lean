# One-zero continuous circle weight with only trivial invariant projections, as a statement

Let $X=\mathbb R/\mathbb Z$ with normalized Haar measure and $H=\ell_2(\mathbb Z^2;\mathbb C)$. This is the statement that there exist $0<\theta<1$ irrational, unitaries $U,V$ on $H$, a vector $e\in H$ and continuous $f:X\to[0,1]$ with precisely one zero $z\in X$. They satisfy $VU=e^{2\pi i\theta}UV$ and $\langle e,U^mV^ne\rangle=1$ at $(m,n)=(0,0)$ and $0$ otherwise for integers $m,n$, and the linear span of these orbit vectors is dense in $H$. The integral of $-\log f$ is $+\infty$ with cost $+\infty$ at its zero.

Identify $X$ with the unit circle by $x\mapsto e^{2\pi i x}$. Transfer $f$ by this identification and extend its value by zero off the unit circle in the continuous functional calculus call at $V$. With $T=Uf(V)$, every star projection $p$ in the commutant of the commutant of $\{U,V\}$ satisfying $(1-p)Tp=0$ is $0$ or $1$. The angle and zero are existential; there is no separate operator-spectrum conclusion in this endpoint.

Haagerup and Schultz (2009) proved that "if T has a Brown measure which is not concentrated on a singleton, then there exists a non-trivial, closed, T-hyperinvariant subspace" affiliated with the factor. As recorded in the OpenAI preprint "Invariant-projection counterexamples for every irrational rotation" (27 September 2026), Zhu, Fang and Shi asked whether such a weighted rotation $Uf(V)$ must have a nontrivial affiliated invariant subspace when $f$ is nonzero almost everywhere, $|f|$ is nonconstant and the Fuglede–Kadison determinant of $f(V)$ is zero. A negative answer has been claimed in an OpenAI preprint, "Invariant-projection counterexamples for every irrational rotation" (27 September 2026).

## Proof depends on

- [Projection criterion for affiliated invariant subspaces](projection-criterion-for-affiliated-invariant-subspaces.md)

## Expansion

The projection criterion identifies $(1-p)Tp=0$ with invariance of the affiliated subspace $pH$. It remains to construct the unitary model and verify the cyclic moment conditions, prove logarithmic divergence without relying on the value at the single zero, and show that the constructed weighted rotation has no invariant projections other than $0$ and $1$.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.ContinuousCircleWeight.main_theorem` in the challenge file [lean/ComparatorChallenges/ContinuousCircleWeight.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ContinuousCircleWeight.lean#L40-L51), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ContinuousCircleWeight.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- U. Haagerup and H. Schultz, *Invariant subspaces for operators in a general II$_1$-factor*, Publ. Math. Inst. Hautes Études Sci. 109 (2009), 19–111, <https://doi.org/10.1007/s10240-009-0018-7>: abstract; read in [arXiv:math/0611256](https://arxiv.org/abs/math/0611256).
- OpenAI, *Invariant-projection counterexamples for every irrational rotation* (27 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Invariant-projection-counterexamples-for-every-irrational-rotation-September-27-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.

# The mod-p base case of the Tate orbit lemma

Let $p$ be prime and $V$ an $\mathbb F_p$-vector space with trivial $C_{p^2}$-action. For $Q=C_{p^2}/C_p$, put $Y=(HV)_{hC_p}$ with its residual $Q$-action. Then $Y^{tQ}\simeq0$. For each integer $i>0$, $(\tau_{[2i,2i+1]}Y)^{tQ}\simeq0$. The latter block is, up to shift, the tensor product over $\mathbb F_p$ with $V$ of the non-split block for $\mathbb F_p$, represented over $\mathbb F_p[Q]$ by $V[Q]\xrightarrow{\gamma-1}V[Q]$ for a generator $\gamma$ of $Q$.

## Proof sketch

For $\mathbb F_p$, the nonzero residual extension class gives the displayed two-term model with Tate-acyclic induced terms. The proof of Lemma I.2.4 gives vanishing for the spliced truncation $\tau_{\le3}Y$. Exactness applied to $\tau_{[2,3]}Y\to\tau_{\le3}Y\to\tau_{\le1}Y$ verifies the bottom block: it is Tate-acyclic and hence non-split, since the split block has nonzero Tate spectrum. Thus it too has the regular-module model of Lemma I.2.5. Tensor the finite block models with $V$; the terms remain induced for arbitrary $V$. Exactness for the finite Postnikov filtrations and Lemma I.2.6(i) give the full vanishing, without commuting Tate with an arbitrary direct sum.

## Depends on

- [The Tate spectrum of a finite group action](../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/tate-spectrum.md)

## Proof depends on

- [A nonsplit two-term complex has zero Tate spectrum](cyclic-tate-two-term-acyclicity.md)
- [Tate vanishing for induced finite-group actions](tate-vanishes-on-induced-actions.md)
- [Postnikov-limit comparison for the finite norm](norm-postnikov-limit-comparison.md)

## Sources

- T. Nikolaus and P. Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Lemma I.2.4 and its proof, pp. 221–222 (printed range $i>0$ and spliced truncations); Lemmas I.2.5–I.2.6, pp. 221–222; the vector-space coefficient reduction in the proof of Lemma I.2.7, pp. 223–224.

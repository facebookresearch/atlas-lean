# Four Prop Three holds

For real polynomials $p$ and $q$ that are monic of degree 3 and each have 3 real roots counted with
multiplicity, $1 / \Phi(p) + 1 / \Phi(q) \le 1 / \Phi(p \boxplus_3 q)$, read in the extended
nonnegative reals, where $1/0 = \infty$ and $1/\infty = 0$. Here $\Phi(p)$ (`Phi`) is $\infty$
when $p$ has a repeated real root and otherwise
$\sum_{\lambda} \bigl(\sum_{\mu \ne \lambda} 1 / (\lambda - \mu)\bigr)^2$, where $\lambda$ and
$\mu$ range over the real roots of $p$, and $p \boxplus_3 q$ is the finite additive convolution
`finiteAdditiveConvolution 3 p q`.

## Sources

- J. Garza Vargas, N. Srivastava and Z. Stier, *The finite free Stam inequality*, Appendix B.4 of M. Abouzaid et al., *First Proof*, arXiv:2602.05192v2 (2026, unrefereed), Theorem B.1, https://arxiv.org/abs/2602.05192v2, which states the inequality for monic real-rooted $p$ and $q$ of every degree $n$; this is its case $n = 3$.

# Polynomial inequalities by uniform NoPE transformers

For every alphabet $\Sigma = \{a_1, \dots, a_m\}$ and every polynomial $p \in \mathbb{Z}[X_1, \dots, X_m]$ of degree $\ell \ge 1$, the language $L_{p>0} = \{w \in \Sigma^* : p(\Psi(w)) > 0\}$ belongs to $\mathrm{NoPE}$-$\mathrm{AHAT}[\le \ell, \mathrm{U}]$.

## Depends on

- [Transformers with averaging hard or softmax attention and no positional encoding](nope-transformers-with-averaging-hard-or-softmax-attention.md)
- [Semialgebraic languages of bounded degree](semialgebraic-languages-of-bounded-degree.md)

## Proof depends on

- [Products of letter frequencies by uniform NoPE transformers](products-of-letter-frequencies-by-uniform-nope-transformers.md)
- [Parallel composition of uniform NoPE transformers](parallel-composition-of-uniform-nope-transformers.md)

## Proof outline

The source's proof homogenizes $p$ to $q = X_0^{\ell} p(X_1/X_0, \dots, X_m/X_0)$, so that $p(x) > 0$ if and only if $q(1, x) > 0$, computes the monomials of $q$ with $\ell$ uniform layers, and combines them by parallel composition.

## Expansion

A good expansion links a settled source, such as a corrected published proof, for the step that combines the monomials of $q$ with their integer coefficients, negative ones included, into a single transformer with $\ell$ uniform layers that accepts exactly the words $w$ with $q(1, \Psi(w)) > 0$.

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Appendix A.1, Proposition A.2, printed p. 14, proved after Lemma A.4, printed pp. 15–16.

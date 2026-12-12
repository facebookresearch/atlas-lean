# Semialgebraic languages of degree at most ℓ by uniform NoPE transformers with ℓ layers

For every $\ell \ge 1$, every semialgebraic language of degree at most $\ell$ is accepted by a transformer with no positional encoding and at most $\ell$ layers, all uniform averaging-hard-attention layers: $\mathrm{SemiAlg}[\le \ell] \subseteq \mathrm{NoPE}$-$\mathrm{AHAT}[\le \ell, \mathrm{U}]$. The translation is effective: the transformer is computed from the polynomials and the Boolean combination that define the language.

## Depends on

- [Transformers with averaging hard or softmax attention and no positional encoding](nope-transformers-with-averaging-hard-or-softmax-attention.md)
- [Semialgebraic languages of bounded degree](semialgebraic-languages-of-bounded-degree.md)

## Proof depends on

- [Polynomial inequalities by uniform NoPE transformers](polynomial-inequalities-by-uniform-nope-transformers.md)
- [Uniform NoPE transformers with at most ℓ layers are closed under union and intersection](uniform-nope-transformer-languages-closed-under-union-and-intersection.md)

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Appendix A.1, Proposition A.1, printed p. 13; Section 3, printed p. 6 (complements, since $p(x) > 0$ fails if and only if $-p(x) + 1 > 0$, and closure under union and intersection); Section 5.1, printed p. 8 ("our translation from polynomials to NoPE-AHAT[U] (and thus SMAT) is effective").

# Continuation translation of concatenated BPA words

Fix a label-indexed BPA presentation and a unary type-constructor name for each process variable. Let $u$ and $v$ be finite words of those variables, either of which may be empty, and let $t$ be a named continuation type. Write $uv$ for word concatenation and $E(w,t)$ for the continuation translation of a word $w$. Then the following are equal as named types:

$$E(uv,t)=E(u,E(v,t)).$$

## Depends on

- [Continuation translation of a BPA word](word-translation.md)

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2 (recursive equations for the word translation); [extended version, Appendix A, p. 32](https://arxiv.org/pdf/2307.13661v2#page=32), proof of Theorem 2.1 (the concatenation equalities in the nonempty-word cases).

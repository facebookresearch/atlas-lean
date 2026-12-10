# Networked public-goods epidemic game

The infection level is high (`true`) or low
(`false`). An individual whose closed neighbourhood exerts the effort `x ≥ 0` is safe with
probability `bh x` at the high level and `bl x` at the low level, and pays `c > 0` per unit of its
own effort. Both benefit functions are three times continuously differentiable, increasing and
strictly concave on `[0, ∞)` in the form `b'' < 0`, and `bh x < bl x`.

## Sources

- S. Pathak and A. A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic Containment on Heterogeneous Networks", arXiv:2207.11578 (2022), Section 3.2 (the benefit `b(𝓔_k(x); ι)`, increasing and strictly concave in effort, with `b(x; h) < b(x; l)`, and the marginal cost `c`).

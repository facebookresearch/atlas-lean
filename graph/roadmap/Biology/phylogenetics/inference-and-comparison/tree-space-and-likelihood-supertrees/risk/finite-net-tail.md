# Finite Net tail

The finite-net step of uniform concentration. If at every parameter the centered risk
can be approximated at a net point to within `ε`, a deviation of at least `t + ε` anywhere
forces a deviation of at least `t` at a net point. Summing bounds at the net points gives
a bound on the real outer probability, without a measurability assumption on the supremum.

This is the finite union-bound step before substituting a covering number and Hoeffding.

## Sources

- Ho and Dinh, [arXiv:2105.01723v1, proof of Lemma 3.4](https://arxiv.org/abs/2105.01723v1).

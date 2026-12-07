# Equivalence of Mealy and Moore machines

Mealy and Moore machines realize the same class of finite-state causal transductions on nonempty inputs up to the Moore machine's initial state output, with no state increase from Moore to Mealy and at most a multiplicative factor of $|\Omega|$ from Mealy to Moore.

Let $\Sigma$ and $\Omega$ be finite nonempty alphabets and consider deterministic [Mealy and Moore machines](mealy-and-moore-machines.md) over $(\Sigma, \Omega)$.

1. **Moore to Mealy (no state blowup).** For every Moore machine $N = (Q, q_0, \Sigma, \Omega, \delta, \mu)$, define the Mealy machine $M = (Q, q_0, \Sigma, \Omega, \delta, \lambda)$ with $\lambda(q, a) = \mu(\delta(q, a))$ for all $q \in Q$ and $a \in \Sigma$. Then $M$ has $|Q|$ states, and for every nonempty input word $w \in \Sigma^+$,

$$
\hat\mu_N(w) = \mu(q_0) \cdot \hat\lambda_M(w).
$$

2. **Mealy to Moore (bounded state blowup).** Conversely, for every Mealy machine $M = (Q, q_0, \Sigma, \Omega, \delta, \lambda)$ and any fixed initial output symbol $\omega_0 \in \Omega$, define the Moore machine $N = (Q', q'_0, \Sigma, \Omega, \delta', \mu')$ with $Q' = Q \times \Omega$, initial state $q'_0 = (q_0, \omega_0)$, transition function

$$
\delta'((q, \omega), a) = \bigl(\delta(q, a),\, \lambda(q, a)\bigr),
$$

and state-output function $\mu'(q, \omega) = \omega$. Then $|Q'| = |Q| \cdot |\Omega|$ (so restricting to reachable states yields at most $|Q| \cdot |\Omega|$ states), and for every nonempty input word $w \in \Sigma^+$,

$$
\hat\mu_N(w) = \omega_0 \cdot \hat\lambda_M(w).
$$

## Depends on

- [Mealy and Moore machines](mealy-and-moore-machines.md)

## Proof depends on

- [Mealy and Moore machines](mealy-and-moore-machines.md)

## Sources

- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, Section 2.7 (Theorems 2.6 and 2.7)
- D. Lee and M. Yannakakis, "Principles and methods of testing finite state machines—a survey", *Proceedings of the IEEE* 84(8):1090–1123, 1996, Section II, <https://doi.org/10.1109/5.533956>

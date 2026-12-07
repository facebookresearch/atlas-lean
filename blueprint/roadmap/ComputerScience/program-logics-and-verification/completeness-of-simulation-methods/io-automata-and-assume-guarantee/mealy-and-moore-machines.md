# Mealy and Moore machines

Mealy and Moore machines are deterministic finite-state transducers mapping input sequences to output sequences, with outputs determined on transitions in a Mealy machine and on states in a Moore machine.

Let $\Sigma$ and $\Omega$ be finite nonempty alphabets (input and output alphabets, respectively).

1. **Mealy machine.** A deterministic *Mealy machine* is a six-tuple $M = (Q, q_0, \Sigma, \Omega, \delta, \lambda)$ consisting of a finite nonempty set of states $Q$, an initial state $q_0 \in Q$, a transition function $\delta : Q \times \Sigma \to Q$, and a transition-output function $\lambda : Q \times \Sigma \to \Omega$. Extending $\delta$ inductively to $\delta^* : Q \times \Sigma^* \to Q$ via $\delta^*(q, \varepsilon) = q$ and $\delta^*(q, w a) = \delta(\delta^*(q, w), a)$, the machine induces the length-preserving causal input–output function $\hat\lambda_M : \Sigma^+ \to \Omega^+$ given on $w = a_1 \cdots a_k \in \Sigma^+$ ($k \ge 1$) by

$$
\hat\lambda_M(a_1 \cdots a_k) = \lambda(q_0, a_1)\, \lambda(q_1, a_2) \cdots \lambda(q_{k-1}, a_k),
$$

where $q_r = \delta^*(q_0, a_1 \cdots a_r)$.

2. **Moore machine.** A deterministic *Moore machine* is a six-tuple $N = (Q, q_0, \Sigma, \Omega, \delta, \mu)$ with finite nonempty state set $Q$, initial state $q_0 \in Q$, transition function $\delta : Q \times \Sigma \to Q$, and state-output function $\mu : Q \to \Omega$. It induces the function $\hat\mu_N : \Sigma^* \to \Omega^+$ given on $w = a_1 \cdots a_k$ ($k \ge 0$) by

$$
\hat\mu_N(a_1 \cdots a_k) = \mu(q_0)\, \mu(q_1) \cdots \mu(q_k).
$$

Two Mealy machines $M_1, M_2$ are *input–output equivalent* if $\hat\lambda_{M_1} = \hat\lambda_{M_2}$ on $\Sigma^+$; two Moore machines $N_1, N_2$ are *input–output equivalent* if $\hat\mu_{N_1} = \hat\mu_{N_2}$ on $\Sigma^*$.

Each deterministic Mealy or Moore machine can also be viewed as a deterministic [untimed automaton](../forward-and-backward-simulations/automata-and-trace-inclusion.md) whose external actions are input–output pairs $(a, b) \in \Sigma \times \Omega$.

## Depends on

- [Automata and trace inclusion](../forward-and-backward-simulations/automata-and-trace-inclusion.md)

## Proof depends on

- [Automata and trace inclusion](../forward-and-backward-simulations/automata-and-trace-inclusion.md)

## Sources

- G. H. Mealy, "A method for synthesizing sequential circuits", *Bell System Technical Journal* 34(5):1045–1079, 1955, <https://doi.org/10.1002/j.1538-7305.1955.tb03788.x>
- E. F. Moore, "Gedanken-experiments on sequential machines", *Automata Studies*, Annals of Mathematics Studies 34, Princeton University Press, 1956, pp. 129–153, <https://doi.org/10.1515/9781400882618-006>
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, Section 2.7

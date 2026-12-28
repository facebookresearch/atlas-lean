# Universality of feedback-linearizable circuits under memoryless feedback

**Setting.** Fix $k \in \mathbb{N}$ and orders $n_1, \dots, n_k \ge 1$ (no $k \ge 1$ or separate smoothness assumption on $f, g_j$ beyond feedback linearizability is needed). A state is a family $x = (x_{i,j})$ of reals with $1 \le i \le k$ and $0 \le j < n_i$. Let $A$ be the drift of the simultaneous integrator chains, $(A\xi)_{i,j} = \xi_{i,j+1}$ for $j + 1 < n_i$ and $(A\xi)_{i,n_i-1} = 0$, and for $v \in \mathbb{R}^k$ let $Bv$ have $v_i$ in coordinate $(i, n_i - 1)$ and $0$ elsewhere. A circuit $x' = f(x) + \sum_j v_j\, g_j(x)$ with smooth vector fields $f, g_1, \dots, g_k$ on the state space is **globally feedback linearizable** if there are a diffeomorphism $T$ of the state space, a smooth $\alpha$ with values in $\mathbb{R}^k$ and a smooth $\beta$ with values in the linear maps of $\mathbb{R}^k$, with $\beta(x)$ invertible for every $x$, such that for all $x$ and $v$

$$DT(x)\Big(f(x) + \sum_{j} \alpha_j(x)\, g_j(x)\Big) = A\,T(x), \qquad DT(x)\Big(\sum_{j} (\beta(x)v)_j\, g_j(x)\Big) = Bv.$$

Let $G$ be a smooth map from the state space to $\mathbb{R}^k$. For an input $u : \mathbb{R} \to \mathbb{R}^k$, a **target solution** is a family $z = (z_1, \dots, z_k)$ of real functions such that, at every $t \ge 0$ and with derivatives taken within $[0, \infty)$ (right derivatives at $0$), each $z_i^{(j)}$ with $j < n_i$ has derivative $z_i^{(j+1)}$ and

$$z_i^{(n_i)}(t) = G_i\big(Z(t)\big) + u_i(t), \qquad Z(t) = \big(z_i^{(j)}(t)\big)_{i,\; j < n_i}.$$

**Theorem.** If the circuit is globally feedback linearizable, there are smooth maps $K$, from pairs of a state and a vector of $\mathbb{R}^k$ to $\mathbb{R}^k$, and $h$, from states to $\mathbb{R}^k$, and a function $C$ with $C(c) > 0$ for every $c > 0$, such that the following hold.

(1) For every $c > 0$ there are $q > C(c)$ and a smooth $P$ with $|q \tanh(P(p)_i)| \le q$ for all $p$ and $i$, and $q \tanh(P(p)_i) = K(p)_i$ for every $i$ whenever $|K(p)_i| \le C(c)$ for all $i$.

(2) For every input $u$ and every target solution $z$ there are an input $u_0$ with $u_0(t) = 0$ for $t \ge 1$ and a curve $x$ with $x(0) = 0$ satisfying, at every $t \ge 0$ (derivative within $[0, \infty)$),

$$x'(t) = f(x(t)) + \sum_{j} K\big(x(t), u(t) + u_0(t)\big)_j\, g_j(x(t)),$$

with $h(x(t)) = (z_1(t), \dots, z_k(t))$ for all $t \ge 1$, and such that for every $c > 0$, if $|u_i(t)| \le c$ and $|z_i^{(j)}(t)| \le c$ for all $i$, all $j < n_i$ and all $t \ge 0$, then $|K(x(t), u(t) + u_0(t))_i| \le C(c)$ for all $i$ and all $t \ge 0$.

## Remarks

The source's claims beyond the statement above.

- By Theorem 1, a fixed dynamical system (Equation 3) of the class $S_n$ that has fading memory can still, given a suitable feedback $K$ and readout function $h$, perform particular computations that need persistent memory. (Maass, Joshi and Sontag 2007, Theoretical Analysis, after Theorem 1.)
- In particular, by Theorem 1, every system (Equation 3) in the class $S_n$, combined with several feedbacks, is as powerful computationally as a universal Turing machine. (Same section, after Theorem 1.)

## Sources

- W. Maass, P. Joshi, E. D. Sontag, "Computational aspects of feedback in neural circuits", PLoS Computational Biology 3 (2007), e165, Theoretical Analysis (Theorem 1 and the bounded-feedback paragraph after it) and Methods ("Definition of feedback equivalence", "Definition of the class $S_n$" with its Lemma, "Details to the proof of Theorem 1", Corollary 3), <https://doi.org/10.1371/journal.pcbi.0020165> (PMC1779299).
- E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Springer (1998), Definition 5.3.1 and Lemma 5.3.5 (feedback equivalence and linearizability).

# Affine process with a possibly vanishing transform

Let $m, n \ge 0$ with $d = m + n \ge 1$, let $D = \mathbb{R}_{\ge0}^m \times \mathbb{R}^n$, and write $I = \{1, \dots, m\}$ and $J = \{m+1, \dots, d\}$ for the
index sets of the two components, $x = (x_I, x_J)$, and $f_u(x) = \exp\langle u, x\rangle$ for $u \in \mathbb{C}^d$ and $x \in D$, where
$\langle u, x\rangle = \sum_k u_kx_k$. An *affine process* is a time-homogeneous Markov process $(X_t, \mathbb P^x)_{t\ge0, x\in D}$ with state space $D$, defined on
a filtered space $(\Omega, \mathcal F, (\mathcal F_t)_{t\ge0})$, with $\mathbb P^x$ the law of the process started at $x$ (so $X_0 = x$ $\mathbb P^x$-almost
surely), for which there are functions $\Phi : \mathbb{R}_{\ge0} \times i\mathbb{R}^d \to \mathbb{C}$ and $\psi : \mathbb{R}_{\ge0} \times i\mathbb{R}^d \to \mathbb{C}^d$ with

$$
\mathbb E^x\bigl[e^{\langle X_t, u\rangle}\bigr] = \Phi(t, u)\,\exp\langle x, \psi(t, u)\rangle \qquad\text{for all } x \in D \text{ and } (t, u) \in \mathbb{R}_{\ge0} \times i\mathbb{R}^d,
$$

where $i\mathbb{R}^d = \{u \in \mathbb{C}^d : \mathrm{Re}\,u = 0\}$. It is not assumed that $\Phi(t, u) \ne 0$. The Markov property holds: for all $s, t \ge 0$, $x \in D$, and bounded Borel $f$, $x \mapsto \mathbb{E}^x[f(X_t)]$ is measurable and $\mathbb{E}^x[f(X_{t+s}) \mid \mathcal{F}_s] = \mathbb{E}^{X_s}[f(X_t)]$ $\mathbb{P}^x$-almost surely. The process is *stochastically continuous* if
$X_t \to X_s$ in probability as $t \to s$, with respect to every $\mathbb P^x$. Write

$$
\mathcal U = \{u \in \mathbb{C}^d : \mathrm{Re}\,u_I \le 0,\ \mathrm{Re}\,u_J = 0\}, \qquad \mathcal U^\circ = \{u \in \mathbb{C}^d : \mathrm{Re}\,u_I < 0,\ \mathrm{Re}\,u_J = 0\},
$$

so that $\mathcal U$ is the set of $u$ for which $f_u$ is bounded on $D$.

Duffie, Filipović and Schachermayer write the right-hand side as $\exp(\phi(t, u) + \langle x, \psi(t, u)\rangle)$, which forces it to be nonzero;
the definition here allows $\Phi(t, u) = 0$.

## Depends on

- [Conditional expectation given a σ-field](../../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 2, Definition 2.1, Remarks 2.2 and 2.3, Assumption 2.4, the notation after it, and the sets (2.2)–(2.3). Read in the publisher's free-to-read published version.

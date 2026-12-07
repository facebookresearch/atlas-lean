# Feller property and generator of a regular affine process

Let $X$ be a [regular affine process](regular-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$, $d = m + n$, $I = \{1, \dots, m\}$, $J = \{m + 1, \dots, d\}$, $x = (y, z) \in D$, and let
$(a, \alpha, b, \beta, c, \gamma, m, \mu)$ be the [admissible parameters](admissible-parameters-of-an-affine-process.md) given by the
[admissible form of its functional characteristics](admissible-form-of-the-functional-characteristics.md), with the truncation function $\chi$ and index notation of the admissible parameters. Function spaces on $D$ are those of the source: $C_0(D)$ is the space of continuous complex
functions on $D$ vanishing at infinity with the supremum norm, $C^k_c(D)$ the compactly supported continuous functions on $D$ that are $k$ times
differentiable in the interior with all partial derivatives of order at most $k$ extending continuously to $D$, and $C^\infty_c(D) = \bigcap_kC^k_c(D)$.
A Markov process with semigroup $(P_t)$ is *Feller* if $P_tC_0(D) \subseteq C_0(D)$ and $P_tf \to f$ in $C_0(D)$ as $t \downarrow 0$; its *infinitesimal generator* $A$ is
$Af = \lim_{t \downarrow 0}(P_tf - f)/t$ in $C_0(D)$, defined on the subspace $\mathcal D(A)$ where the limit exists, and a *core* of $A$ is a subspace of $\mathcal D(A)$ on
which the restriction of $A$ has closure $A$.

Then $X$ is a Feller process, $C^\infty_c(D)$ is a core of its generator $A$, $C^2_c(D) \subseteq \mathcal D(A)$, and for $f \in C^2_c(D)$

$$
\begin{aligned}
Af(x) ={}& \sum_{k,l=1}^d\bigl(a_{kl} + \langle\alpha_{I,kl}, y\rangle\bigr)\frac{\partial^2f(x)}{\partial x_k\partial x_l} + \langle b + \beta x, \nabla f(x)\rangle - \bigl(c + \langle\gamma, y\rangle\bigr)f(x)\\
&+ \int_{D\setminus\{0\}}\bigl(f(x + \xi) - f(x) - \langle\nabla_Jf(x), \chi_J(\xi)\rangle\bigr)\,m(d\xi)\\
&+ \sum_{i=1}^m\int_{D\setminus\{0\}}\bigl(f(x + \xi) - f(x) - \langle\nabla_{J(i)}f(x), \chi_{J(i)}(\xi)\rangle\bigr)\,y_i\,\mu_i(d\xi),
\end{aligned}
$$

where $\alpha_{I,kl} = (\alpha_{1,kl}, \dots, \alpha_{m,kl})$.

## Depends on

- [Regular affine process](regular-affine-process.md)
- [Admissible form of the functional characteristics of a regular affine process](admissible-form-of-the-functional-characteristics.md)

## Proof depends on

- [The exponents of a regular affine process solve the generalized Riccati equations](exponents-of-a-regular-affine-process-solve-the-riccati-equations.md)

## Proof outline

The source proves this as Proposition 8.2 with Lemmas 8.1, 8.3 and 8.4: it works on the space $L(\Theta)$ spanned by the functions $e^{\langle v, y\rangle}g(z)$ with $v \in \mathbb{C}_{--}^m$ and
$g$ rapidly decreasing, shows by Fourier inversion and the transform formula that $P_t$ maps $C_0(D)$ to itself and is strongly continuous there, and identifies the generator on a
dense core. A proof must establish Lemmas 8.1, 8.3 and 8.4 and the density and Fourier-inversion steps as pages of their own.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 8, Lemmas 8.1, 8.3, 8.4 and Proposition 8.2. Read in the publisher's open-access copy (Project Euclid).

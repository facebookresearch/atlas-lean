# Characterization of regular affine processes

Let $D = \mathbb{R}_+^m \times \mathbb{R}^n$, $d = m + n$, $I = \{1, \dots, m\}$, $J = \{m + 1, \dots, d\}$, write $x = (y, z) \in D$ and $u = (v, w) \in \mathcal U = \mathbb{C}_-^m \times i\mathbb{R}^n$ with
$\mathbb{C}_- = \{\zeta : \mathrm{Re}\,\zeta \le 0\}$, $f_u(x) = e^{\langle u, x\rangle}$, and use the truncation function $\chi$ and the index notation of the
[admissible parameters](admissible-parameters-of-an-affine-process.md). Function spaces on $D$ are those of the source: $C_0(D)$ is the space of continuous complex
functions on $D$ vanishing at infinity with the supremum norm, $C^k_c(D)$ the compactly supported continuous functions on $D$ that are $k$ times
differentiable in the interior with all partial derivatives of order at most $k$ extending continuously to $D$, and $C^\infty_c(D) = \bigcap_kC^k_c(D)$.
A Markov process with semigroup $(P_t)$ is *Feller* if $P_tC_0(D) \subseteq C_0(D)$ and $P_tf \to f$ in $C_0(D)$ as $t \downarrow 0$; its *infinitesimal generator* $A$ is
$Af = \lim_{t \downarrow 0}(P_tf - f)/t$ in $C_0(D)$, defined on the subspace $\mathcal D(A)$ where the limit exists, and a *core* of $A$ is a subspace of $\mathcal D(A)$ on
which the restriction of $A$ has closure $A$.

*(i)* Let $X$ be a [regular affine process](regular-affine-process.md). Then $X$ is a Feller process, $C^\infty_c(D)$ is a core of its generator $A$,
$C^2_c(D) \subseteq \mathcal D(A)$, and there are admissible parameters $(a, \alpha, b, \beta, c, \gamma, m, \mu)$ such that for $f \in C^2_c(D)$

$$
\begin{aligned}
Af(x) ={}& \sum_{k,l=1}^d\bigl(a_{kl} + \langle\alpha_{I,kl}, y\rangle\bigr)\frac{\partial^2f(x)}{\partial x_k\partial x_l} + \langle b + \beta x, \nabla f(x)\rangle - \bigl(c + \langle\gamma, y\rangle\bigr)f(x)\\
&+ \int_{D\setminus\{0\}}\bigl(f(x + \xi) - f(x) - \langle\nabla_Jf(x), \chi_J(\xi)\rangle\bigr)\,m(d\xi)\\
&+ \sum_{i=1}^m\int_{D\setminus\{0\}}\bigl(f(x + \xi) - f(x) - \langle\nabla_{J(i)}f(x), \chi_{J(i)}(\xi)\rangle\bigr)\,y_i\,\mu_i(d\xi),
\end{aligned}
$$

where $\alpha_{I,kl} = (\alpha_{1,kl}, \dots, \alpha_{m,kl})$. Moreover $P_tf_u(x) = \exp\bigl(\phi(t, u) + \langle\psi(t, u), x\rangle\bigr)$ for all $t \ge 0$, $u \in \mathcal U$ and $x \in D$, where
$\phi$ and $\psi = (\psi_Y, \psi_Z)$ solve the generalized Riccati equations

$$
\phi(t, u) = \int_0^tF(\psi(s, u))\,ds,\qquad \partial_t\psi_Y(t, u) = R_Y\bigl(\psi_Y(t, u), e^{\beta_Zt}w\bigr),\quad \psi_Y(0, u) = v,\qquad \psi_Z(t, u) = e^{\beta_Zt}w,
$$

with $\beta_Z = (\beta^\top)_{JJ}$, $\beta^Y_i = ((\beta^\top)_{i1}, \dots, (\beta^\top)_{id})$ for $i \in I$, and

$$
\begin{aligned}
F(u) &= \langle au, u\rangle + \langle b, u\rangle - c + \int_{D\setminus\{0\}}\bigl(e^{\langle u, \xi\rangle} - 1 - \langle u_J, \chi_J(\xi)\rangle\bigr)\,m(d\xi),\\
R^Y_i(u) &= \langle\alpha_iu, u\rangle + \langle\beta^Y_i, u\rangle - \gamma_i + \int_{D\setminus\{0\}}\bigl(e^{\langle u, \xi\rangle} - 1 - \langle u_{J(i)}, \chi_{J(i)}(\xi)\rangle\bigr)\,\mu_i(d\xi),\qquad i \in I.
\end{aligned}
$$

*(ii)* Conversely, for admissible parameters $(a, \alpha, b, \beta, c, \gamma, m, \mu)$ there is a unique regular affine semigroup $(P_t)$ whose generator satisfies the display of
part (i) on $C^2_c(D)$, and $P_tf_u(x) = \exp(\phi(t, u) + \langle\psi(t, u), x\rangle)$ for all $t \ge 0$, $u \in \mathcal U$ and $x \in D$, with $\phi$ and $\psi$ the solutions of the
generalized Riccati equations above.

## Depends on

- [Regular affine process](regular-affine-process.md)
- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)

## Proof depends on

- [Admissible form of the functional characteristics of a regular affine process](admissible-form-of-the-functional-characteristics.md)
- [The exponents of a regular affine process solve the generalized Riccati equations](exponents-of-a-regular-affine-process-solve-the-riccati-equations.md)
- [Feller property and generator of a regular affine process](feller-property-and-generator-of-a-regular-affine-process.md)
- [Solutions of the generalized Riccati equations](solutions-of-the-generalized-riccati-equations.md)
- [Regular semiflows and regular affine processes](regular-semiflows-and-regular-affine-processes.md)
- [Finite measures with equal characteristic functions are equal](../../../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/ext-of-char-fun.md)

## Proof

The source states that part (i) summarizes Propositions 5.2, 6.4 and 8.2 and that part (ii) follows from Propositions 6.1 and 7.4; the combination is written out here.

*Part (i).* Let $X$ be regular affine, with functional characteristics $F = \partial_t^+\phi(0, \cdot)$ and $R = \partial_t^+\psi(0, \cdot)$. By the admissible form of the functional characteristics
there are admissible parameters $(a, \alpha, b, \beta, c, \gamma, m, \mu)$ for which $F$ and $R^Y$ are given by the two displays for $F$ and $R^Y_i$ above and $R^Z(u) = \beta_Zw$. By the
Riccati result for the exponents, $\phi$ and $\psi$ extend continuously to $\mathbb{R}_+ \times \mathcal U$, the transform formula $P_tf_u(x) = \exp(\phi(t, u) + \langle\psi(t, u), x\rangle)$ holds there, and
$\phi$, $\psi$ solve $\partial_t\phi = F(\psi)$, $\phi(0, u) = 0$ and $\partial_t\psi = R(\psi)$, $\psi(0, u) = u$; written in coordinates, $\psi_Z(t, u) = e^{\beta_Zt}w$, the equation for $\psi_Y$ is the one
displayed in part (i), and $\phi$ is the integral of $F(\psi)$. By the Feller result, stated for the parameters given by the admissible form of the functional characteristics,
which are the parameters above, $X$ is Feller, $C^\infty_c(D)$ is a core of $A$, $C^2_c(D) \subseteq \mathcal D(A)$, and $Af$ is given by the generator display with these parameters.

*Part (ii), existence.* For admissible parameters, let $F$ and $R$ be the functions they define. The solutions $\Phi$, $\Psi$ of the generalized Riccati equations, extended to
$\mathbb{R}_+ \times \mathcal U$, form a regular semiflow (part 2 of the semiflow result), which determines a regular affine process $X$ with exponents $\phi = \Phi$ and $\psi = \Psi$ (part 1).
Its functional characteristics are $\partial_t^+\Phi(0, \cdot) = F(\Psi(0, \cdot)) = F$ and $\partial_t^+\Psi(0, \cdot) = R$, since $\Psi(0, u) = u$. Applying part (i) to $X$, the admissible parameters
of $X$ give the same functions $F$ and $R$; the representation of these functions by admissible parameters is unique (the uniqueness clause of the Lévy–Khintchine
representation, which the semiflow result's Lemma 7.1 provides), so they are the given parameters, and the generator of $X$ satisfies the display with them. Its
transforms are given by $\phi = \Phi$ and $\psi = \Psi$.

*Part (ii), uniqueness.* Let $(P'_t)$ be a regular affine semigroup whose generator satisfies the display on $C^2_c(D)$ with the given parameters. By part (i) applied to it, its
generator satisfies the display with its own admissible parameters, and its exponents solve the generalized Riccati equations for the functions $F'$, $R'$ those parameters
define. Write $A^\sharp g$ for the right-hand side of the generator display with the given parameters and $A'^\sharp g$ for it with the parameters of $(P'_t)$, for $g \in C^2(D)$ bounded with
bounded first and second derivatives; both agree with the generator of $(P'_t)$ on $C^2_c(D)$. Fix $u \in \mathcal U$ and $x \in D$, and take $\chi_n \in C^\infty_c(\mathbb{R}^d)$ with $0 \le \chi_n \le 1$,
$\chi_n = 1$ on the ball of radius $n$ about $0$, and first and second derivatives bounded uniformly in $n$. For $n > |x| + 1$ the local terms of $A^\sharp(f_u\chi_n)(x)$ and
$A^\sharp f_u(x)$ coincide, and the jump integrands

$$
f_u\chi_n(x + \xi) - f_u\chi_n(x) - \langle\nabla(f_u\chi_n)(x), \chi(\xi)\rangle
$$

coincide with those of $f_u$ for $|\xi| < 1$ and are bounded in modulus by
$2 + \sqrt d\,|u|$ for $|\xi| \ge 1$, since $|f_u| \le 1$ on $D$, $\nabla(f_u\chi_n)(x) = uf_u(x)$ and $|\chi_k| \le 1$; and they converge pointwise to those of $f_u$ as $n \to \infty$. The
admissibility conditions make $m$ and each $\mu_i$ finite on $\{|\xi| \ge 1\}$, so dominated convergence gives $A^\sharp(f_u\chi_n)(x) \to A^\sharp f_u(x)$, and likewise for $A'^\sharp$. Since
$A^\sharp(f_u\chi_n) = A'^\sharp(f_u\chi_n)$, the limits agree, and the computation in the source's Remark 2.8 gives $A^\sharp f_u(x) = (F(u) + \langle R(u), x\rangle)f_u(x)$ and the same with
$F'$, $R'$. As $f_u(x) \ne 0$, $F'(u) + \langle R'(u), x\rangle = F(u) + \langle R(u), x\rangle$ for all $x \in D$, and $D$ contains $0$ and the basis vectors, so $F' = F$ and $R' = R$. Both
$(\phi', \psi')$ and $(\Phi, \Psi)$ then solve the same equations with the same initial values; by the uniqueness clause of the Riccati result they agree on $\mathbb{R}_+ \times \mathcal U^\circ$,
hence by continuity on $\mathbb{R}_+ \times \mathcal U$. So $P'_tf_u(x) = P_tf_u(x)$ for all $u \in \mathcal U$ and $x \in D$. Fix $t$ and $x$, and extend $p_t(x, \cdot)$ and $p'_t(x, \cdot)$ by $0$ outside $D$ to finite Borel measures on
$\mathbb{R}^d \supseteq D$, with its standard inner product, so that $D$ sits in $\mathbb{R}^d$ coordinate by coordinate. For $s \in \mathbb{R}^d$ the characteristic function of the extension of
$p_t(x, \cdot)$ at $s$ is $\int_De^{i\langle\xi, s\rangle}\,p_t(x, d\xi) = P_tf_{is}(x)$, the transform at $u = is \in i\mathbb{R}^d \subseteq \mathcal U$, and likewise for $p'_t(x, \cdot)$. So the two extensions have equal
characteristic functions, hence are equal, and $p'_t(x, \cdot) = p_t(x, \cdot)$ on $D$ for all $t$ and $x$: the semigroups coincide.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 2 (notation, (2.2) and (2.12)–(2.19)) and Theorem 2.7, proved in Sections 3–10. Read in the publisher's open-access copy (Project Euclid).

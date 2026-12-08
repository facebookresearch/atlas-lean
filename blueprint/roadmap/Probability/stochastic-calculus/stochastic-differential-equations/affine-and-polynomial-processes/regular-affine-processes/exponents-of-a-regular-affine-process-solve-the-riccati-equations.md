# The exponents of a regular affine process solve the generalized Riccati equations

Let $X$ be a [regular affine process](regular-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$ with exponents $\phi$, $\psi$, and let $F$ and $R$ be its functional characteristics, of
the [admissible form](admissible-form-of-the-functional-characteristics.md). Then $\phi$ and $\psi$ have a unique continuous extension to $\mathbb{R}_+ \times \mathcal U$,
$\mathcal U = \mathbb{C}_-^m \times i\mathbb{R}^n$, such that $P_tf_u(x) = e^{\phi(t, u) + \langle\psi(t, u), x\rangle}$ for all $(t, u) \in \mathbb{R}_+ \times \mathcal U$ and $x \in D$, and for every $u \in \mathcal U$ the functions
$\phi(\cdot, u)$ and $\psi(\cdot, u)$ are continuously differentiable and solve $\partial_t\phi(t, u) = F(\psi(t, u))$, $\phi(0, u) = 0$ and $\partial_t\psi(t, u) = R(\psi(t, u))$, $\psi(0, u) = u$.

## Depends on

- [Regular affine process](regular-affine-process.md)
- [Admissible form of the functional characteristics of a regular affine process](admissible-form-of-the-functional-characteristics.md)

## Proof depends on

- [Extension of the exponents of a regular affine process in time](extension-of-the-exponents-of-a-regular-affine-process.md)
- [Solutions of the generalized Riccati equations](solutions-of-the-generalized-riccati-equations.md)

## Proof outline

The source proves this as Proposition 6.4: on the set $\mathcal O$ of the linked extension, the semiflow identities (3.8)–(3.9) give the right-hand derivatives
$\partial_t^+\phi = F(\psi)$ and $\partial_t^+\psi = R(\psi)$ (its (3.13)–(3.14)); a continuous function with a continuous right-hand derivative is continuously differentiable, so $\phi$, $\psi$ agree
with the solutions $\Phi$, $\Psi$ for $u \in \mathcal U^\circ$ up to the exit time from $\mathcal O$, which is therefore infinite because $\Phi$ stays finite; and a limiting argument passes to
$u$ on the boundary of $\mathcal U$. A proof must establish, as pages of their own:

- the semiflow identities (3.8)–(3.9) and the right-hand derivatives (3.13)–(3.14) on $\mathcal O$;
- that a continuous real function on an interval with a continuous right-hand derivative is continuously differentiable;
- the limiting argument for $u$ on the boundary of $\mathcal U$.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 3 ((3.7)–(3.14)) and Section 6, Proposition 6.4. Read in the publisher's open-access copy (Project Euclid).

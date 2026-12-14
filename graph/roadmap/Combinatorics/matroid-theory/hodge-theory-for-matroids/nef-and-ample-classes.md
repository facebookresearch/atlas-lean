# Nef and ample classes in the Chow ring of a matroid

Let $M$ be a loopless matroid of rank $r + 1$ with [Bergman fan](bergman-fan.md) $\Sigma_M$ in
$N_{E,\mathbb{R}}$, a unimodular fan. A function $\ell \colon |\Sigma_M| \to \mathbb{R}$ on the
support of $\Sigma_M$ is **piecewise linear** if it is continuous and its restriction to each cone
of $\Sigma_M$ is the restriction of a linear function on $N_{E,\mathbb{R}}$; two piecewise linear
functions are **equivalent** if they differ by the restriction of a linear function on
$N_{E,\mathbb{R}}$. The real vector space of piecewise linear functions modulo linear functions is
$A^1(\Sigma_M)_\mathbb{R}$. It is the degree-one part of the
[Chow ring](chow-ring.md) $A^*(M)_\mathbb{R}$ of $M$, the generator
[$x_F$](x.md) of a [nonempty proper flat](proper-flat.md) $F$ being the class of the Courant function
of $e_F$, the piecewise linear function that is $1$ at $e_F$ and $0$ at every other primitive ray
generator.

For a cone $\sigma$ of $\Sigma_M$, the link of $\sigma$ is the set of cones $\sigma'$ of $\Sigma_M$
that lie in a cone of $\Sigma_M$ containing $\sigma$ and meet $\sigma$ only in $0$. A piecewise
linear function $\ell$ is

- **convex around $\sigma$** if it is equivalent to a piecewise linear function that is zero on
  $\sigma$ and nonnegative on the rays of the link of $\sigma$;
- **strictly convex around $\sigma$** if it is equivalent to a piecewise linear function that is
  zero on $\sigma$ and positive on the rays of the link of $\sigma$;

and it is **convex** (respectively **strictly convex**) if it is so around every cone of
$\Sigma_M$. The **ample cone** $K_M \subseteq A^1(M)_\mathbb{R}$ is the set of classes of strictly
convex piecewise linear functions on $\Sigma_M$, an open convex cone, and the **nef cone**
$N_M \subseteq A^1(M)_\mathbb{R}$ is the set of classes of convex piecewise linear functions on
$\Sigma_M$, a closed convex cone. A class is **ample** if it lies in $K_M$ and **nef** if it lies
in $N_M$.

## Remarks

See also on main: [The class $\ell(c)$](ell-class.md) and
[Strictly submodular function](is-strictly-submodular.md).

## Depends on

- [Bergman fan of a matroid](bergman-fan.md), for the fan $\Sigma_M$
- [The Chow ring $A^*(M)_\mathbb{R}$ of a matroid](chow-ring.md), for the ring whose degree-one
  part the classes lie in
- [The generator $x_F$ of the Chow ring](x.md), for the generators identified with Courant
  functions
- [Nonempty proper flats of a matroid](proper-flat.md), for the flats labelling the generators

## Sources

- K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
  (2018), 381–452, read in arXiv:1511.02888v2, <https://arxiv.org/abs/1511.02888>: Section 4.1,
  pp. 12–13 (piecewise linear functions on a unimodular fan, Courant functions and
  $A^1(\Sigma)_\mathbb{R}$), Section 4.2 and Definitions 4.1 and 4.2, p. 14 (the link of a cone,
  convexity, the ample cone and the nef cone), Section 5.1, p. 21 (the degree-one part of the Chow
  ring of a fan is $A^1(\Sigma)$, the variables being the Courant functions), and Section 5.3,
  pp. 22–23 (for $\Sigma = \Sigma_M$ the variables are labelled by the nonempty proper flats, with
  the incomparability and linear relations). The arXiv version was read; it was not confirmed
  against the published text.

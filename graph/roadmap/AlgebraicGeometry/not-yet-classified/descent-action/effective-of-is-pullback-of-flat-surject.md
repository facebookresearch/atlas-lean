# Effective of is Pullback of flat surjective

Let $s : S' \to S$ and $x' : X' \to S'$ be morphisms of schemes. Let $A$ be a
descent action on $x'$ along $s$: its map $a : X' \times_S S' \to X'$ lies over
the second projection, so $x' \circ a = \operatorname{pr}_2$. The unit law says
that $a \circ (\mathrm{id}_{X'}, x') = \mathrm{id}_{X'}$, and the cocycle law
says that acting successively along two $S'$ coordinates agrees with acting
directly along the last one.

Suppose the first projection and $a$ exhibit $X' \times_S S'$ as the kernel
pair of a flat, surjective, quasi-compact morphism $p : X' \to Y$. If
$f : Y \to S$ satisfies $f \circ p = s \circ x'$, then
$(p, x') : X' \to Y \times_S S'$ is an isomorphism over $S'$ that intertwines
$A$ with the canonical descent action on $Y \times_S S'$ along $s$.

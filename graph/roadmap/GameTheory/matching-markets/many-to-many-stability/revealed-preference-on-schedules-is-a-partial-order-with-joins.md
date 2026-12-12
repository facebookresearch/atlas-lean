# Revealed preference on schedules is a partial order with joins

Let $C$ be a consistent and persistent [schedule choice function](schedule-choice-functions-and-revealed-preference.md) with acceptable schedules $A$. Then revealed preference $\succeq$ is a partial order on $A$, and any two $x, y \in A$ have the least upper bound $x \curlyvee y = C(x \vee y)$ in it. So $(A, \succeq)$ is a join-semilattice.

The source states transitivity and the least upper bound; reflexivity and antisymmetry follow directly from the definitions and are proved here.

## Depends on

- [Schedule choice functions and revealed preference](schedule-choice-functions-and-revealed-preference.md)

## Proof depends on

- [Persistent schedule choice functions are subadditive and stationary](persistent-schedule-choice-functions-are-subadditive-and-stationary.md)

*Acceptable schedules are fixed points.* If $x = C(w) \in A$, then $C(w) \le x \le w$, so consistency gives $C(x) = C(w) = x$.

*Reflexivity and antisymmetry.* For $x \in A$, $C(x \vee x) = C(x) = x$, so $x \succeq x$. If $x \succeq y$ and $y \succeq x$, then $x = C(x \vee y) = y$.

*Associativity.* $C$ is stationary. For $x, y, z \in A$, stationarity gives

$$(x \curlyvee y) \curlyvee z = C(C(x \vee y) \vee z) = C(x \vee y \vee z),$$

and likewise

$$x \curlyvee (y \curlyvee z) = C(C(y \vee z) \vee x) = C(x \vee y \vee z).$$

*Transitivity.* If $x \succeq y$ and $y \succeq z$, that is $x \curlyvee y = x$ and $y \curlyvee z = y$, then

$$x \curlyvee z = (x \curlyvee y) \curlyvee z = x \curlyvee (y \curlyvee z) = x \curlyvee y = x,$$

so $x \succeq z$.

*Least upper bound.* $x \curlyvee y$ is acceptable, and

$$(x \curlyvee y) \curlyvee x = C(x \vee y \vee x) = x \curlyvee y,$$

so $x \curlyvee y \succeq x$, and likewise $x \curlyvee y \succeq y$. If $z \succeq x$ and $z \succeq y$, then

$$z \curlyvee (x \curlyvee y) = (z \curlyvee x) \curlyvee y = z \curlyvee y = z,$$

so $z \succeq x \curlyvee y$.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 2.1, Corollary 1 and its proof; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>

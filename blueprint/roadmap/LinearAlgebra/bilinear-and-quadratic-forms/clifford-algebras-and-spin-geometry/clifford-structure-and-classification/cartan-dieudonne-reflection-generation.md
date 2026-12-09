# Cartan–Dieudonné theorem on reflection generation of orthogonal groups

Over any field of characteristic not two, every isometry of a finite-dimensional nondegenerate quadratic space is a composition of at most $\dim V$ hyperplane reflections, with the determinant determined by the parity of the number of reflections.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$, let $(V, Q)$ be a nondegenerate quadratic space of finite dimension $n = \dim_K V \ge 0$, and write $\mathrm{O}(V, Q) = \{\varphi \in \mathrm{GL}(V) : Q(\varphi(v)) = Q(v)\}$ and $\mathrm{SO}(V, Q) = \{\varphi \in \mathrm{O}(V, Q) : \det(\varphi) = 1\}$.

**Theorem (Cartan–Dieudonné).** Every orthogonal transformation $\varphi \in \mathrm{O}(V, Q)$ can be written as a product

$$
\varphi = \tau_{u_1} \circ \tau_{u_2} \circ \cdots \circ \tau_{u_k}
$$

of $k \le n$ hyperplane reflections along anisotropic vectors $u_1, \dots, u_k \in V$ ($Q(u_i) \ne 0$), with the empty product representing $\mathrm{id}_V$ when $k = 0$.

Moreover:

1. **Determinant parity:** $\det(\varphi) = (-1)^k$, so $\varphi \in \mathrm{SO}(V, Q)$ if and only if $\varphi$ is a product of an even number of hyperplane reflections (at most $2\lfloor n/2 \rfloor$).
2. **Sharpness:** The bound $k \le n$ is sharp for every $n \ge 0$, attained by $-\mathrm{id}_V$ (which equals the product of the $n$ reflections along any orthogonal basis of $(V, Q)$ and cannot be expressed with fewer than $n$ reflections because $\dim\ker(\mathrm{id}_V - \tau_{u_1}\cdots\tau_{u_k}) \ge n - k$).

## Expansion

Statement prerequisites:

- [Reflection attached to a vector and a linear form](../../../linear-maps-and-duality/linear-reflections/reflections/reflection.md)

Proof prerequisites:

- [Reflection attached to a vector and a linear form](../../../linear-maps-and-duality/linear-reflections/reflections/reflection.md)
- [Diagonalization of quadratic forms](../../diagonalization-of-quadratic-forms.md)

## Sources

- É. Cartan, *Leçons sur la théorie des spineurs*, Hermann, Paris, 1938 (English transl. *The Theory of Spinors*, Dover, 1981; real and complex spaces).
- J. Dieudonné, *Sur les groupes classiques*, Hermann, Paris, 1948 (general fields of characteristic not two).
- T. Y. Lam, [*Introduction to Quadratic Forms over Fields*](https://doi.org/10.1090/gsm/067), Graduate Studies in Mathematics 67, AMS, 2005, Ch. 1 (Foundations).
- W. Scharlau, [*Quadratic and Hermitian Forms*](https://doi.org/10.1007/978-3-642-69971-9), Grundlehren der mathematischen Wissenschaften 270, Springer, 1985, Ch. 1.

# A Krivine abstraction step contracts one head block

Let $n$ be a positive integer, $u$ a grouped lambda term and $e$ an environment. Suppose a finite stack of closures has at least $n$ entries. Write it as $\varphi_1,\ldots,\varphi_n$ from the top, followed by a possibly empty suffix $\rho$. Let $e'$ be the frame of these first $n$ closures in that order, with parent $e$.

The abstraction rule replaces $\lambda_n u$ by $u$, changes $e$ to $e'$ and leaves $\rho$ on the stack. Decoding gives one grouped weak head contraction:

$$
(\lambda_n u)[e]\,\bar\varphi_1\cdots\bar\varphi_n\bar\rho
\longrightarrow u[e']\bar\rho.
$$

Here $t[e]$ denotes the value of the closure $(t,e)$, $\bar\varphi$ the value of a closure $\varphi$, and $\bar\rho$ the remaining values supplied as arguments in stack order (see [Decode](../decode-3.md)). The [Head Step](../head-step.md) consumes the whole block at once. It substitutes the closed arguments in slot order, using the dummy constant for a missing slot of that block, without reducing any argument or contracting a redex under an abstraction.

## Sources

- J.-L. Krivine, [*A call-by-name lambda-calculus machine*](https://www.irif.fr/~krivine/articles/lazymach.pdf), author copy dated 4 October 2006, §2, pp. 6–8, weak head reduction, the abstraction rule and the third case of the proof of Theorem 3. The result for raw terms that allow adjacent abstraction blocks is proved here.
- Published version: *Higher-Order and Symbolic Computation* 20(3) (2007), [199–207](https://doi.org/10.1007/s10990-007-9018-9) (not read; unverified).

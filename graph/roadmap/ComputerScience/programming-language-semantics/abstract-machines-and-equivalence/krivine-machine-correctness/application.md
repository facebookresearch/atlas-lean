# Pushing a Krivine argument preserves the decoded term

Let $u,v$ be grouped lambda terms, $e$ an environment and $\pi$ any finite stack of closures, possibly empty. Write $t[e]$ for the value of the closure $(t,e)$ and $t[e]\bar\pi$ for that value applied to the values of the stack entries in order, top first (see [Decode](../decode-3.md)).

The application rule takes $(u\,v,e,\pi)$ to $(u,e,(v,e)\mathbin{::}\pi)$, where $::$ pushes a closure on top. The two decoded terms are equal:

$$
(u\,v)[e]\bar\pi = u[e]\,v[e]\bar\pi.
$$

## Sources

- J.-L. Krivine, [*A call-by-name lambda-calculus machine*](https://www.irif.fr/~krivine/articles/lazymach.pdf), author copy dated 4 October 2006, §2, pp. 7–8, the application rule and the first case of the proof of Theorem 3. The result for raw terms that allow adjacent abstraction blocks is proved here.
- Published version: *Higher-Order and Symbolic Computation* 20(3) (2007), [199–207](https://doi.org/10.1007/s10990-007-9018-9) (not read; unverified).

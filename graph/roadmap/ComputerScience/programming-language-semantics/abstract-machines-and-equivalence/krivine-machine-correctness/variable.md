# A successful Krivine lookup preserves the decoded term

Let $e$ be an environment, $\pi$ any finite stack of closures, and $\nu,i$ nonnegative integers. Suppose that following $\nu$ parent links from $e$ and taking slot $i$ in the resulting frame gives the closure $(u,\varepsilon)$ (see [Lookup](../lookup.md)). Slots start at zero, so $i$ corresponds to position $i+1$ in Krivine’s notation.

The variable rule takes $(\langle\nu,i\rangle,e,\pi)$ to $(u,\varepsilon,\pi)$. The decoded terms are equal:

$$
\langle\nu,i\rangle[e]\bar\pi = u[\varepsilon]\bar\pi.
$$

Here $t[e]$ is the value of $(t,e)$, and $\bar\pi$ supplies the values of the stack entries as arguments, top first, with no arguments for the empty stack (see [Decode](../decode-3.md)).

## Sources

- J.-L. Krivine, [*A call-by-name lambda-calculus machine*](https://www.irif.fr/~krivine/articles/lazymach.pdf), author copy dated 4 October 2006, §2, pp. 7–8, the variable rule and the second case of the proof of Theorem 3. The result for raw terms that allow adjacent abstraction blocks is proved here.
- Published version: *Higher-Order and Symbolic Computation* 20(3) (2007), [199–207](https://doi.org/10.1007/s10990-007-9018-9) (not read; unverified).

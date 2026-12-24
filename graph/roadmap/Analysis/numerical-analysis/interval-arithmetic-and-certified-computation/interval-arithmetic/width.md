# Width of an interval

For an additive commutative group $\alpha$ with a partial order such that $a \le b$ implies $c + a \le c + b$, the *length* of a [nonempty interval](interval.md) $[a, b]$ of $\alpha$ is $b - a$. For $\alpha = \mathbb{R}$ this is the *width* $w([a, b]) = b - a$ of an interval in interval arithmetic.

## Sources

- Mathlib, `Mathlib/Algebra/Order/Interval/Basic.lean`: the definition `NonemptyInterval.length`.
- S. M. Rump, "Verification methods: Rigorous results using floating-point arithmetic", *Acta Numerica* 19 (2010), 287–449, Section 5.2: the diameter $d(X)$ of a real interval $X$, its upper bound minus its lower bound, as a measure of overestimation. Author's corrected copy: <https://www.tuhh.de/ti3/paper/rump/Ru10.pdf>

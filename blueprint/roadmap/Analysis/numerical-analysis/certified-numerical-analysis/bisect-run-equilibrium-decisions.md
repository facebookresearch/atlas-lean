# Certified enclosure of the equilibrium root

The equilibrium capstone encloses the root in $[0, 1]$ of the equation $x + e^x = 2$, that is, of $f(x) = x + e^x - 2$. Its recorded [decisions](equilibrium-decisions.md) are $T, F, F, F, T, T, T, F, T, F$, where $T$ keeps the left half and $F$ the right half of the current bracket. Applied to the initial bracket $[0, 1]$ in exact rational arithmetic, the ten [bisection](bisect-run.md) steps end in the bracket

$$\left[\tfrac{453}{1024},\ \tfrac{227}{512}\right].$$

Since the capstone's initial bracket is $[0, 1]$ and its decisions are this run, this bracket is the [certified enclosure](enclosure.md) of the capstone root. By the enclosure and tolerance fields of a [certified root](certified-root.md), the root lies in it, and its width $1/1024$ is within the recorded tolerance $1/1000$.

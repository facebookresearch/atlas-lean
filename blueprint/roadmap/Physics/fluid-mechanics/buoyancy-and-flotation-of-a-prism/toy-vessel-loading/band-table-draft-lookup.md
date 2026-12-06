# Draft lookup in a table of horizontal bands

A stepped toy hull gives an exact arithmetic exercise: fill its horizontal bands from the bottom until the requested volume is reached. The lookup returns a height, or no answer if the volume is outside the table. It takes a **volume**, not a load mass.

Use exact rational numbers in one consistent system of length, area and volume units. A valid table has an integer $n\ge 1$, heights $0=h_0<h_1<\cdots<h_n$, and one positive area $a_i$ for each band $0\le i<n$. Define the prefix volumes by

$$
C_0=0,\qquad C_{i+1}=C_i+a_i(h_{i+1}-h_i).
$$

For any rational target volume $q$, define $D(q)$ by the following finite lookup. Its result is either a rational height or **no answer**, a value distinct from height zero.

1. If $q<0$ or $q>C_n$, return no answer.
2. Otherwise inspect $i=0,\ldots,n-1$ in increasing order. Stop at the **first** $i$ with $q\le C_{i+1}$ and return

$$
h_i+\frac{q-C_i}{a_i}.
$$

The scan stops after at most $n$ band tests: step 1 already ensured $q\le C_n$, so the last test cannot fail. At the stopping index, $q\le C_{i+1}$ by the successful test. Also $C_i\le q$: for $i=0$ this is the lower range check, and for $i>0$ the previous test failed, so $C_i<q$. All areas and thicknesses are positive, making $C$ strictly increasing and each divisor nonzero. In particular $D(0)=0$, $D(C_n)=h_n$, and a target exactly at a shared knot gets its height from the band below. Empty tables, repeated heights and zero-area bands are excluded inputs, not additional meanings of “no answer.”

## Try the lookup

Suppose the two bands occupy heights 0–2 and 2–5 cm with areas 400 and 800 cm². The prefix volumes are 0, 800 and 3200 cm³. At 2400 cm³ the first band is already full; the remaining 1600 cm³ fills 2 cm of the second band. The answer is 4 cm. At 800 cm³ the answer is 2 cm, at 3200 it is 5 cm, and at 3201 there is no answer.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Strang and E. Herman, *Calculus Volume 2*, [§2.2, “Determining Volumes by Slicing,” constant-cross-section cylinder](https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing). Each increment here is area times thickness.
- T. Driscoll and R. Braun, *Fundamentals of Numerical Computation*, [§5.2, “Piecewise linear interpolation,” Eq. (5.2.1)](https://fncbook.com/pwlin/). Here the tabulated pairs for interpolation are **(cumulative volume, height)**. The scan and endpoint convention specify how to select the segment.

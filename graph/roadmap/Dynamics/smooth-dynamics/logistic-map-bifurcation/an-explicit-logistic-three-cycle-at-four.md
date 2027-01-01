# An explicit logistic three-cycle at four

Let $L_4(x)=4x(1-x)$ on $[0,1]$ and put $c=\cos(\pi/9)$. The three distinct points

$$\frac{1+c}{2},\qquad 1-c^2,\qquad 4c^2(1-c^2)$$

form one orbit of least period three. Starting at the first point, $L_4$ visits the second and then the third before returning to the first.

## Depends on

- [Logistic Map](logistic-map.md)

## Proof depends on

- [Iterated tent map via the fractional part](../../../ComputerScience/machine-learning/neural-networks/iterated-tent-map-as-a-feedforward-relu-network/tent-iter-succ-eq-tent-fract.md)
- [The full tent and the quadratic map at four](../../low-dimensional-dynamics/finite-branch-interval-models/tent-and-quadratic-at-four.md)

## Expansion

On $[0,1]$ let $T(x)=1-|2x-1|$ be the full tent map, on the tent-map side of the [conjugacy](../../low-dimensional-dynamics/finite-branch-interval-models/tent-and-quadratic-at-four.md). For $n\ge1$, the [iterate formula](../../../ComputerScience/machine-learning/neural-networks/iterated-tent-map-as-a-feedforward-relu-network/tent-iter-succ-eq-tent-fract.md) says that $T^n(x)$ is the value of $T$ at the fractional part of $2^{n-1}x$. For $0\le j<2^{n-1}$ this gives the two adjacent branches

$$
T^n(x)=
\begin{cases}
2^n x-2j, & \dfrac{2j}{2^n}\le x\le \dfrac{2j+1}{2^n},\\[6pt]
2(j+1)-2^n x, & \dfrac{2j+1}{2^n}\le x\le \dfrac{2j+2}{2^n}.
\end{cases}
$$

At the right endpoint $x=(2j+2)/2^n$ the fractional part is $0$, and both sides are $0$ because $T(0)=T(1)=0$. Use these formulas to verify the third return and show that the first point is not fixed. Teschl, §11.2, p. 295, (11.7), lists the three coordinates without printing this calculation.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=306), AMS GSM 140, author’s preliminary version, §11.2, p. 295, (11.7): the author reports that solving the third-return equation at parameter four yields two three-cycles and displays these three points as one of them; the calculation is not printed.

## Related topics

- [The full tent and the quadratic map at four](../../low-dimensional-dynamics/finite-branch-interval-models/tent-and-quadratic-at-four.md): the conjugacy page counts the points of least period three at parameter four; the coordinates above specify one of their orbits.

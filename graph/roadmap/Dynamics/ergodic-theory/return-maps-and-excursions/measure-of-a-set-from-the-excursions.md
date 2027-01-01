# The measure of a set recovered from the excursions from a section

Let $T$ preserve a $\sigma$-finite measure $\mu$ on a measurable space $X$, and suppose that $T$ is [conservative](wandering-and-conservative-parts.md) and [ergodic](return-clock-and-section-law.md). Let $Y\subseteq X$ be measurable with $0<\mu(Y)<\infty$, with [positive return time](return-clock-and-section-law.md) $\varphi$, and let $H$ be the measurable set of the points whose orbits visit $Y$ infinitely often. For measurable $B\subseteq X$ put

$$
N_B(y)=\sum_{n=0}^{\varphi(y)-1}1_B(T^ny)\quad(y\in Y\cap H),\qquad N_B(y)=0\quad(y\in Y\setminus H).
$$

Almost every point of $Y$ lies in $H$, and $\varphi$ is finite on $Y\cap H$. So $N_B$ is a measurable version of the [induced function](induced-function.md) of $1_B$. It satisfies

$$
\int_YN_B\,d\mu=\sum_{n=0}^\infty\int_Y1_{\{\varphi>n\}}(y)\,1_B(T^ny)\,d\mu(y)=\mu(B).
$$

The map $T$ need not be invertible, and $\mu(B)$ may be infinite.

## Depends on

- [Summing an observable over one excursion](induced-function.md)
- [Return times, invariant section probability and induced ergodicity](return-clock-and-section-law.md)

## Proof depends on

- [Return times, invariant section probability and induced ergodicity](return-clock-and-section-law.md), for the induced map on a section of finite measure, Kac's identity and the conull set of points that visit the section infinitely often
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md), for sums of nonnegative functions and for increasing unions of sets

## Expansion

Compare the identity with Lemma 2(ii) of the lecture notes cited below.

## Sources

- R. Zweimüller, *Surrey Notes on Infinite Ergodic Theory*, lecture notes, 2009, Section 3, Lemma 2, (3.10), and its proof, p. 15 (not read; unverified): background, for the occupation identity.
- The proof given here, through the induced system on a larger section of finite measure, is derived here.

# Linear increase/decrease controls

For every positive number of users $n$ and positive goal load $G$, there is a linear congestion-control model with the following specified data.

A state is a load vector $x:\operatorname{Fin}(n)\to\mathbb R$, with [total load](chiu-jain-aimd-congestion-control/total.md)

$$
X(x)=\sum_i x_i.
$$

The common feedback bit is $1$ exactly when $G<X(x)$ and is $0$ otherwise. For any parameters $a_I,b_I,a_D,b_D\in\mathbb R$, the [raw linear update](chiu-jain-aimd-congestion-control/linear-step.md) is

$$
x_i^+=
\begin{cases}
a_I+b_Ix_i,&\text{if the feedback is }0,\\
a_D+b_Dx_i,&\text{if the feedback is }1.
\end{cases}
$$

A discrete-time load sequence $x(t)$ is an admissible trajectory exactly when every $x_i(t)$ is nonnegative and

$$
x(t+1)=\operatorname{linearStep}(a_I,b_I,a_D,b_D,G,x(t))
$$

for every slot $t$, with no clipping. A state is efficient within tolerance $\varepsilon$ exactly when

$$
0<\varepsilon\quad\text{and}\quad |X(x)-G|<\varepsilon.
$$

A trajectory converges to fairness exactly when its [Jain fairness index](jain-s-fairness-index.md) tends to $1$.

## Remarks

The source's claims beyond the statement above. Other declaration pages state formal instances of the raw law as follows.

- [AIMD is the raw law with additive increase and multiplicative decrease](chiu-jain-aimd-congestion-control/aimd-step-eq-linear-step.md).
- [AIAD agrees with the raw law whenever its additive decrease does not clip](chiu-jain-aimd-congestion-control/aiad-step-eq-linear-step-of-nonneg.md).
- [The separately defined AIAD step clips negative loads at zero](chiu-jain-aimd-congestion-control/aiad-step.md).

Chiu and Jain list the source-level examples in §1.3 as:

> (1) Multiplicative Increase/Multiplicative Decrease
>
> (2) Additive Increase/Additive Decrease
>
> (3) Additive Increase/Multiplicative Decrease
>
> (4) Multiplicative Increase/Additive Decrease

## Sources

- D.-M. Chiu and R. Jain, "Analysis of the increase and decrease algorithms for congestion avoidance in computer networks", *Computer Networks and ISDN Systems* 17(1):1–14, 1989, [scan](https://courses.cs.duke.edu/spring09/cps214/papers/chiu-aimd.pdf), Sections 1.3–1.4.

# Innes live-or-die and debt contracts under limited liability

With risk neutrality, limited liability and the monotone likelihood ratio property, the optimal financing contract gives the investor all output below a threshold and nothing above; requiring monotone investor payoffs makes standard debt optimal.

**Setting.** A risk-neutral entrepreneur chooses effort $e\in[\underline{e},\overline{e}]$ at convex cost $c(e)$; output $x\in[0,\overline{x}]$ has density $f(x\mid e)>0$ with $f_e/f$ strictly increasing in $x$. A risk-neutral investor supplies $I>0$ and receives repayment $r(x)$ with limited liability $0\le r(x)\le x$. Assume the first-order approach is valid, so the program is

$$
\max_{e,\,r}\int_0^{\overline{x}}(x-r(x))f(x\mid e)\,dx-c(e)\quad\text{s.t.}\quad\int_0^{\overline{x}}r(x)f(x\mid e)\,dx\ge I,\quad\int_0^{\overline{x}}(x-r(x))f_e(x\mid e)\,dx=c'(e),
$$

and that at the optimum $e^*$ is interior and $I$ is strictly below expected output.

**Theorem (Innes 1990).**

1. There is $z\in(0,\overline{x})$ such that the optimal repayment is, almost everywhere, $r(x)=x$ for $x<z$ and $r(x)=0$ for $x>z$.
2. If in addition $r$ must be nondecreasing, the optimal repayment is standard debt, $r(x)=\min(x,D)$ for some face value $D\in(0,\overline{x})$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Innes (1990), Limited Liability and Incentive Contracting with Ex-ante Action Choices, Journal of Economic Theory 52, 45–67](https://doi.org/10.1016/0022-0531(90)90066-s)

# Exponential damping on an upper semicircle

Fix $R>0$ and traverse the upper semicircle from $R$ to $-R$ by $\gamma_R(\theta)=Re^{i\theta}$, $0\le\theta\le\pi$. Suppose $f$ is a continuous complex-valued function on that arc and $M\ge0$ satisfies $|f(z)|\le M$ there. For every real $s>0$,

$$
\left|\int_{\gamma_R} f(z)e^{isz}\,dz\right|\le\frac{\pi M}{s}.
$$

Here $\int_{\gamma_R}g(z)\,dz$ denotes the oriented integral $\int_0^\pi g(\gamma_R(\theta))\gamma_R'(\theta)\,d\theta$. No values of $f$ inside the semicircle are needed.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [section 8, “Applications of Cauchy’s Residue Theorem”](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S8_0708.pdf#page=2), Lemma 8.1 and its proof, printed p. 81.

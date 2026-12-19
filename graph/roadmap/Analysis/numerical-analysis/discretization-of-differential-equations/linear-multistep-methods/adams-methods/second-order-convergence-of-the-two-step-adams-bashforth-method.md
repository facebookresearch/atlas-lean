# Second-order convergence of the two-step Adams–Bashforth method

Let $T > 0$, let $\|\cdot\|$ be the Euclidean norm on $\mathbb{R}^d$, let $f : [0, T] \times \mathbb{R}^d \to \mathbb{R}^d$ be continuous and satisfy $\|f(t, y) - f(t, z)\| \le L\|y - z\|$ for all $t \in [0, T]$ and all $y, z \in \mathbb{R}^d$, and let the solution $y$ of $y' = f(t, y)$, $y(0) = \eta$, be three times continuously differentiable on $[0, T]$. For an integer $N \ge 1$, the step $h = T/N$ and $t_n = nh$, apply the two-step [Adams–Bashforth method](adams-methods.md)

$$Y_{n+2} = Y_{n+1} + h\Big(\tfrac32 f(t_{n+1}, Y_{n+1}) - \tfrac12 f(t_n, Y_n)\Big) \qquad (0 \le n \le N - 2)$$

to starting values $Y_0, Y_1 \in \mathbb{R}^d$. Let $K \ge 0$. There is a constant $C$, independent of $N$, such that for every $N \ge 1$ and all starting values with $\|Y_0 - \eta\| + \|Y_1 - y(h)\| \le K h^2$,

$$\max_{0 \le n \le N} \|Y_n - y(t_n)\| \le C h^2 .$$

For $N = 1$ no step is taken and the bound is the hypothesis on the starting values.

## Depends on

- [Adams methods](adams-methods.md)
- [Linear multistep method](../linear-multistep-method.md)
- [Error bound for vector-valued perturbed linear difference equations](../error-bound-for-vector-valued-perturbed-linear-difference-equations.md)

## Proof depends on

- [Orders, error constants and stability intervals of the Adams methods](orders-and-stability-intervals-of-adams-methods.md)
- [The two-step Adams–Bashforth method is zero-stable](two-step-adams-bashforth-method-is-zero-stable.md)
- [Dahlquist equivalence theorem](../dahlquist-equivalence-theorem.md)
- [Error bound for vector-valued perturbed linear difference equations](../error-bound-for-vector-valued-perturbed-linear-difference-equations.md)

## Sources

- E. Hairer and G. Wanner, *Linear multistep method*, Scholarpedia 5(4):4591, 2010, revision #91436, doi:10.4249/scholarpedia.4591: Section 1, where the solution of the initial value problem may be scalar- or vector-valued, formula (5) for $k = 2$, Section 1.4 (Adams methods have $\rho(\zeta) = (\zeta - 1)\zeta^{k-1}$) and Section 1.5, the convergence theorem: a stable method of order $r$ is convergent of order $r$, that is, for sufficiently accurate starting approximations the global error is $O(h^r)$ on compact intervals. <http://www.scholarpedia.org/article/Linear_multistep_method>
- E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, Mathematical Institute, University of Oxford, version of 2 March 2022, for scalar equations: Section 3.4.2, Theorem 10 (Dahlquist), the global error is $O(h^p)$ when the solution has $p + 1$ continuous derivatives and the truncation error is $O(h^p)$, p. 37; Section 3.7.2, the two-step Adams–Bashforth row, order $2$, p. 47. The last paragraph of Section 1, p. 4, states that everything in the notes extends in a straightforward way to systems $y' = f(x, y)$ with $y \in \mathbb{R}^m$ and the Euclidean norm. <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, for multistep methods (not read; unverified).

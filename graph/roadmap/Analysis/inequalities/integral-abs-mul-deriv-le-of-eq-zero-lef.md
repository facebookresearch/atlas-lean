# Opial's inequality with one boundary condition

Let $\alpha, \beta$ be real numbers and
let $f : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $[\alpha, \beta]$ with
$f(\alpha) = 0$. Then

$$\int_\alpha^\beta |f(x) f'(x)|\,dx \le \frac{\beta - \alpha}{2} \int_\alpha^\beta |f'(x)|^2\,dx.$$

The integrals are oriented interval integrals. No order between $\alpha$ and $\beta$ is
assumed: for $\beta < \alpha$ the left side is $\le 0$ and the right side is a product of two
nonpositive numbers, so the inequality holds trivially. The source statement, with
$\alpha \le \beta$, is the special case.

## Sources

- MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level I (Real functions; Inequalities in real analysis), problem `ma_proofbench_l1_76`.

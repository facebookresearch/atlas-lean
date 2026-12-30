# Weighted Hardy inequality on the annulus

For $r > 0$ let $B_r$ be the open disc of
radius $r$ about the origin of $\mathbb{R}^2$, let $|x|$ be the Euclidean norm, and let
$\phi(x) = \max\{|x| - 1, 0\}$ be the distance from $x$ to the closed unit disc. Let
$\Omega_1 = B_3 \setminus \overline{B}_1$ and $\Omega_2 = B_3 \setminus \overline{B}_2$, with
Lebesgue measure. For every real number $p \ge 1$ there is a constant $C > 0$ such that every
function $u \colon \mathbb{R}^2 \to \mathbb{R}$ that is continuously differentiable on $\Omega_1$
satisfies

$$\|u\|_{L^p(\Omega_1)} \le C \|\phi \, |\nabla u|\|_{L^p(\Omega_1)} + C \|u\|_{L^p(\Omega_2)}.$$

No finiteness assumption is needed: if either norm on the right is infinite, the bound holds
trivially. The source statement, which assumes $\|\phi \, |\nabla u|\|_{L^p(\Omega_1)}$ and
$\|u\|_{L^p(\Omega_2)}$ finite, is the special case of finite norms.

## Sources

- MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level II (Functional analysis; Linear function spaces and their duals), problem `ma_proofbench_l2_77`.

# LLL on a generating set with one dependent vector

**Setting.** Let $b_1, \dots, b_h$ be linearly independent vectors of $\mathbb{R}^m$ and $L = L(b_1, \dots, b_h)$ the lattice they generate. Let $1 \le j \le h$ and let $b^{\mathrm{new}} = \sum_{i=j}^{k} v_i b_i$ with $j \le k \le h$ and integers $v_j, \dots, v_k$ not all zero. Then the $h+1$ vectors

$$(b_1, \dots, b_{j-1}, b^{\mathrm{new}}, b_j, \dots, b_h)$$

generate $L$ and are linearly dependent. A basis $(c_1, \dots, c_h)$ is *LLL-reduced with factor $\epsilon$*, for $0 < \epsilon < 1$, if it is size-reduced, $|\mu_{i,j}| \le \frac12$ for $1 \le j < i \le h$ with $\mu_{i,j}$ the Gram–Schmidt coefficients, and $\|c_{i+1}^* + \mu_{i+1,i} c_i^*\|^2 \ge (1-\epsilon)\|c_i^*\|^2$ for $1 \le i < h$, where $c_i^*$ are the Gram–Schmidt vectors; if no factor is given, $\epsilon = 0.01$.

**Definition.** The *LLL insertion step* replaces the basis $(b_1, \dots, b_h)$ by an LLL-reduced basis $(c_1, \dots, c_h)$ of $L$, with factor $\epsilon$, computed from the generating set $(b_1, \dots, b_{j-1}, b^{\mathrm{new}}, b_j, \dots, b_h)$ by "calling LLL on the generating set": the output consists of $h$ linearly independent vectors that generate $L$, so that the dependency among the $h+1$ input vectors is removed. It is the step of the block Korkine–Zolotarev algorithm that follows the insertion of a shorter vector $b^{\mathrm{new}}$ between $b_{j-1}$ and $b_j$. The page specifies the output of the step; it names no algorithm for it.

## Remarks

The source's claims beyond the statement above. In the block Korkine–Zolotarev algorithm, "If $\|b_j^*\| > \lambda_1(L_{[j,k]})$, then $b^{\mathrm{new}} = \sum_{i=j}^{k} v_i b_i$ is inserted between $b_{j-1}$ and $b_j$. This means that we no longer have a basis, so LLL is called on the generating set $(b_1, \dots, b_{j-1}, b^{\mathrm{new}}, b_j, \dots, b_h)$, to give rise to a new LLL-reduced basis $(b_1, \dots, b_h)$" (Section 3.1). Algorithm 1 describes line 6 as "insert the new vector in the lattice at the start of the current block, then remove the dependency in the current block, update $\mu$", and runs LLL "at stage $j$". The source specifies the step as above; it defines no algorithm for it, proves no property of it, and gives no bound on the running time of this call. The LLL algorithm of the page linked below is defined for a basis; this step uses a variant that accepts a linearly dependent generating set.

## Depends on

- [The Lenstra–Lenstra–Lovász algorithm](the-lenstralenstralovasz-algorithm.md)

## Sources

- Yuanmi Chen, Phong Q. Nguyen, "BKZ 2.0: Better Lattice Security Estimates", ASIACRYPT 2011, Lecture Notes in Computer Science 7073, pp. 1–20, Springer, https://doi.org/10.1007/978-3-642-25385-0_1, Section 2 (LLL-reduced bases with factor $\epsilon$, p. 5), Section 3.1 and Algorithm 1, line 6 (pp. 5–6).

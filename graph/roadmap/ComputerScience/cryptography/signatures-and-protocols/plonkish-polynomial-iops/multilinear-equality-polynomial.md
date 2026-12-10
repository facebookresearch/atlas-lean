# Properties of the multilinear equality polynomial

Let $s \ge 1$ and let $F$ be a field. The
equality polynomial $\widetilde{\mathrm{eq}}(x,y)=\prod_{i=1}^{s}(x_iy_i+(1-x_i)(1-y_i))$ in
$F[x_1,\dots,x_s,y_1,\dots,y_s]$ (`eqPoly`) has the following properties.

- It has degree at most $1$ in every variable.
- Its evaluation at $(x,y) \in F^s \times F^s$ is $\prod_{i=1}^{s}(x_iy_i+(1-x_i)(1-y_i))$
  (`equalityPoly x y`).
- For $a,b \in \{0,1\}^s$, embedded in $F^s$ by `boolVec`, its value is $1$ if $a=b$ and $0$
  otherwise.
- For every $f:\{0,1\}^s\to\{0,1\}$ and $r \in F^s$, the Boolean multilinear extension
  `multilinearExt f r` equals $\sum_{b\in\{0,1\}^s}\widetilde{\mathrm{eq}}(r,b)\,f(b)$, with $f(b)$
  read as $0$ or $1$ in $F$.
- For every $f:\{0,1\}^s\to F$ and $r \in F^s$, the field-valued multilinear extension
  `tableMultilinearExt f r` equals $\sum_{b\in\{0,1\}^s}\widetilde{\mathrm{eq}}(r,b)\,f(b)$.
- For every $r \in F^s$, the counted construction `eqTableCounted` on the list $(r_1,\dots,r_s)$
  returns exactly the ordered doubling list `eqTable` of length $2^s$, whose entries as a multiset
  are the values $\widetilde{\mathrm{eq}}(r,b)$ for $b\in\{0,1\}^s$, and charges at most $3\cdot2^s$
  field operations (one subtraction and two multiplications per old entry).

The precise operation count is for the doubling routine specified here; the cited table bound is
asymptotic.

## Sources

- Srinath Setty, "Spartan: Efficient and General-Purpose zkSNARKs without Trusted Setup", CRYPTO (2020), IACR ePrint 2019/550, §2.2 for the multilinear extension and the equality indicator, and §7.2 for the asymptotic table bound.
- Binyi Chen, Benedikt Bünz, Dan Boneh and Zhenfei Zhang, "HyperPlonk: Plonk with Linear-Time Prover and High-Degree Custom Gates", EUROCRYPT (2023), IACR ePrint 2022/1355, §3.2 for the coordinate product.

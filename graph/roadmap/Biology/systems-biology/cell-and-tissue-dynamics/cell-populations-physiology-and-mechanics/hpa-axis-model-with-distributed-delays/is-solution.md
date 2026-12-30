# Solutions of the distributed-delay HPA axis model

Through time $T$, the CRH, ACTH,
cortisol and receptor paths $x,y,z,r$ are continuous on $(-\infty,T]$, with bounded
nonnegative histories on $(-\infty,0]$. Write $D_i$ for the distributed delay with density
$h_i$. The feedbacks are specified only on $[0,\infty)$. To evaluate the equations on real
paths without assuming positivity, put $F_i(v)=f_i(\max\{0,v\})$. For $0\le t\lt T$ the
right derivatives satisfy

$$
\begin{aligned}
x'&=k_1 F_1(D_{31}z)-w_1 x,\\
y'&=k_2 F_2(r D_{32}z)D_1 x-w_2 y,\\
z'&=k_3 D_2 y-w_3 z,\\
r'&=k_4(\xi+F_3(r D_{34}z))-w_4 r.
\end{aligned}
$$

## Sources

- [E. Kaslik and M. Neamţu, *Stability and Hopf bifurcation analysis of a four-dimensional hypothalamic-pituitary-adrenal axis model with distributed delays* (§2) (not read; unverified)](<https://doi.org/10.48550/arXiv.1709.08936>).

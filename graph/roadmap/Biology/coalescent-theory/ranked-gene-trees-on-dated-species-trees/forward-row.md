# Forward Row

The initial table is $F_0(\ell)=\mathbf{1}_{\ell=n}$. For finite epoch
$e$ with populations $P$ and duration $t$, put $F_{e+1}(\ell)=0$ for $\ell\lt g_{e+1}$;
otherwise set

$$F_{e+1}(\ell)=\sum_{k=\max(\ell,g_e)}^n F_e(k) D_P(n-k,k-\ell,t).$$

Here $g_e$ is the minimum-lineage cutoff and $D_P$ the spectral sum. The row after $r$
epochs uses the first $r$ available epochs, including all of them if $r>n-2$.

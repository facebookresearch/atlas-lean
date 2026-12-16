# Melitz–Ottaviano model of heterogeneous firms with linear demand

Let the set of countries be finite and nonempty. In each country $i$ there are $L_i>0$ consumers, each endowed with one unit of labor. Varieties $\omega$ lie in a measurable space; country $i$ has a measure $\nu_i$ on it and a measurable set $\Omega_i$ of available varieties. Each variety $\omega$ has an origin country $o(\omega)$ and a unit labor requirement $c(\omega)\in[0,c_M]$. Per-consumer consumption $q^c_{\omega i}\ge0$ vanishes for $\omega\notin\Omega_i$, and $q^c_{\cdot i}$ and its square are $\nu_i$-integrable on $\Omega_i$.

**Preferences and demand.** For every $q_0\ge0$ and every $q\ge0$ on $\Omega_i$ with $q$ and $q^2$ integrable on $\Omega_i$,
$$U_i(q_0,q)=q_0+\alpha\int_{\Omega_i}q\,d\nu_i-\frac{\gamma}{2}\int_{\Omega_i}q^2\,d\nu_i-\frac{\eta}{2}\Bigl(\int_{\Omega_i}q\,d\nu_i\Bigr)^2,\qquad\alpha,\gamma,\eta>0.$$
Let $Q^c_i=\int_{\Omega_i}q^c_{\omega i}\,d\nu_i$ and let $p^{\max}_i=\alpha-\eta Q^c_i$ be the choke price. At every price $p\ge0$, per-consumer demand in $i$ is $d_i(p)=\max\{0,(p^{\max}_i-p)/\gamma\}$, and total demand is $L_i\,d_i(p)$. For $\omega\in\Omega_n$, $q^c_{\omega n}=d_n\bigl(p_n(o(\omega),c(\omega))\bigr)$, and if $q^c_{\omega n}>0$ then $p_n(o(\omega),c(\omega))=\alpha-\gamma q^c_{\omega n}-\eta Q^c_n$.

**Numeraire and technology.** In every country the numeraire's consumption and output are positive, its price and the wage equal $1$, producing $y\ge0$ units of it takes $y$ units of labor, and its output maximizes revenue minus labor cost, the numeraire price times $y$ minus the wage times the labor needed to produce $y$, over all $y\ge0$. Producing $y\ge0$ units of a differentiated variety with unit labor requirement $c\ge0$ takes $cy$ units of labor.

**Entry and trade.** An entrant pays a sunk cost of $f_E>0$ units of labor and draws $c$ from a probability measure $G$ on $\mathbb R$ with $G([0,c_M]^{\mathrm c})=0$, where $c_M\ge0$. Trade costs list the destination first: $\tau_{ii}=1$ and $\tau_{ni}>1$ for $n\ne i$; for $y\ge0$, shipping $\tau_{ni}y$ units from $i$ delivers $y$ units in $n$, and the delivered unit cost of unit labor requirement $c$ is $\tau_{ni}c$.

**Pricing, cutoff and free entry.** For all countries $n,i$ and every $c\ge0$, the price $p_n(i,c)\ge0$ maximizes $(p-\tau_{ni}c)\,L_n d_n(p)$ over $p\ge0$; write $\pi_{ni}(c)$ for that maximized profit. If $\tau_{ni}c>p^{\max}_n$, then $L_n d_n(p_n(i,c))=0$. The domestic cutoff $c_{Di}\ge0$ satisfies $\pi_{ii}(c_{Di})=0$, $\pi_{ii}(c)>0$ for $0\le c<c_{Di}$, and $L_i d_i(p_i(i,c))=0$ for $c>c_{Di}$. Each $\pi_{ni}$ and $\sum_n\pi_{ni}$ is $G$-integrable, and for every $i$, $\int\sum_n\pi_{ni}(c)\,dG(c)=f_E$.

## Sources

- M. J. Melitz and S. J. Redding, "Heterogeneous firms and trade", in G. Gopinath, E. Helpman and K. Rogoff (eds.), *Handbook of International Economics*, Vol. 4, Elsevier, 2014, pp. 1–54, <https://doi.org/10.1016/B978-0-444-54314-1.00001-X> (read in the authors' copy of the typeset chapter), Section 8 (preferences, inverse demand (26), the choke price (27), technology, entry and trade costs).
- The model on this page is the survey chapter's restatement, not the original definitions of Melitz and Ottaviano (2008), whose published version was not read.
- M. J. Melitz and G. I. P. Ottaviano, "Market size, trade, and productivity", *Review of Economic Studies* 75(1):295–316, 2008, <https://doi.org/10.1111/j.1467-937X.2007.00463.x> (the original model)

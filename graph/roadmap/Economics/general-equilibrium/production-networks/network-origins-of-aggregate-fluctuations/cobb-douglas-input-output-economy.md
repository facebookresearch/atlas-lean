# Cobb–Douglas input–output economy

An economy with a finite set $I$ of $n$ sectors has a labor share $\alpha \in (0,1)$, an input–output matrix $W = (w_{ij})_{i, j \in I}$ with $w_{ij} \ge 0$ and every row sum equal to one, $\sum_{j \in I} w_{ij} = 1$, a probability distribution $F_i$ on $\mathbb R$ for each sector $i$, and a normalization constant $A > 0$. The sectoral productivity shocks are $z_i = e^{\varepsilon_i}$, where the log shock $\varepsilon_i$ has the distribution $F_i$, independently across sectors. A representative household supplies one unit of labor inelastically and has utility $A \prod_{i \in I} c_i^{1/n}$ over consumption. Sector $i$ is competitive and produces

$$x_i = z_i^{\alpha}\, \ell_i^{\alpha} \prod_{j \in I} x_{ij}^{(1-\alpha) w_{ij}}$$

from labor $\ell_i \ge 0$ and quantities $x_{ij} \ge 0$ of the goods $j$; $w_{ij}$ is the share of good $j$ in sector $i$'s intermediate inputs. An input $j$ with $w_{ij} = 0$ contributes the factor $x_{ij}^{0} = 1$, even when $x_{ij} = 0$.

The economy is the data $\alpha$, $W$, $(F_i)_{i \in I}$ and $A$ with these conditions; the independence of the log shocks is expressed by their [joint law](shock-law.md), the product $\bigotimes_i F_i$. The set $I$ may be empty ($n = 0$); the conditions on $W$ then hold vacuously, and the empty product makes the utility the constant $A$.

## Remarks

Other pages state these related results.

- The [joint law of the shocks](shock-law.md).
- The [competitive equilibrium](is-competitive-equilibrium.md) of the economy at given log shocks.
- The [degree of a sector](degree.md), the [average degree](average-degree.md) and the [coefficient of variation of the degrees](coefficient-of-variation.md).
- The [influence vector](influence-vector.md) and the [existence of its Leontief inverse](is-unit-one-sub-smul-transpose.md).

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 2, equations (1) and (2) and Assumption 1, which are stated there with the sectors numbered $1, \dots, n$; the economy as a structure holding these data is introduced here.

# Calcium carbonate compensation and stabilizing lysocline feedback

When riverine carbonate supply to the deep ocean is balanced by burial of $\mathrm{CaCO_3}$ on seafloor shallower than a compensation depth that deepens with the deep carbonate-ion concentration, the steady state is unique and globally stable: a carbonate depletion shoals that depth, cuts burial below supply and is undone.

Let $c(t)>0$ be the mean deep-ocean carbonate-ion concentration, and let the ocean's dissolved-carbonate inventory be $Vc$ with a fixed effective capacity $V>0$ (kg of seawater). The carbonate budget is

$$
V\,\dot c=S-B(c),
$$

where $S>0$ is the constant supply of carbonate from continental weathering delivered by rivers and $B(c)\ge0$ is the burial rate of $\mathrm{CaCO_3}$, both in mol per year. Burial is modeled as $B(c)=r\,a(z_c(c))$, where $r>0$ is a constant rain rate of $\mathrm{CaCO_3}$ to the seafloor per unit area, $a(z)$ is the seafloor area shallower than depth $z$, continuous and strictly increasing on $[0,H]$ with $a(0)=0$, and $z_c(c)\in[0,H]$ is the compensation depth: rain reaching seafloor shallower than $z_c$ is buried and rain reaching deeper seafloor dissolves. Assume that $z_c$ is continuous and nondecreasing in $c$ and strictly increasing on the interval $J=\{c>0:0<z_c(c)<H\}$, and that $B(c_-)<S<B(c_+)$ for some $c_-<c_+$ in $J$.

An idealized example, which identifies the compensation depth with the [saturation horizon](calcium-carbonate-saturation-state-omega.md) rather than asserting that they coincide physically, takes a deep ocean of uniform $c$, constant $[\mathrm{Ca^{2+}}]$ and continuous strictly increasing $K_{\mathrm{sp}}^{\ast}(z)$, and sets $z_c(c)=0$ if $[\mathrm{Ca^{2+}}]c\le K_{\mathrm{sp}}^{\ast}(0)$, $z_c(c)=H$ if $[\mathrm{Ca^{2+}}]c\ge K_{\mathrm{sp}}^{\ast}(H)$, and otherwise the unique $z_c$ with $K_{\mathrm{sp}}^{\ast}(z_c)=[\mathrm{Ca^{2+}}]c$.

**Theorem.** (1) There is exactly one steady state $c^{\ast}>0$, it lies in $(c_-,c_+)\subset J$, and $B(c^{\ast})=S$. (2) For every $c(0)>0$ there is a unique solution on $[0,\infty)$; it is monotone and converges to $c^{\ast}$. (3) If a perturbation, such as invasion of fossil $\mathrm{CO_2}$, lowers $c$ to some $c<c^{\ast}$, then $z_c(c)\le z_c(c^{\ast})$, with strict inequality when $c\in J$, burial falls below supply, $B(c)<S$, and $c$ increases back toward $c^{\ast}$; a rise above $c^{\ast}$ is undone symmetrically. (4) If $B$ is differentiable at $c^{\ast}$ with $B'(c^{\ast})>0$, the linearized recovery time is $V/B'(c^{\ast})$.

## Depends on

- [Invariance of seawater total alkalinity under CO2 exchange versus calcification](total-alkalinity-invariance-under-co2-gas-exchange.md)

## Proof depends on

None.

## Expansion

$B$ is continuous and nondecreasing, strictly increasing on the interval $J$ (an interval because $z_c$ is monotone), equal to $0$ below $J$ and to $r\,a(H)$ above it. Since $B(c_-)<S<B(c_+)$, the intermediate value theorem gives a root of $B=S$ in $(c_-,c_+)$, and monotonicity rules out roots outside $J$ or a second root inside it; hence $S-B(c)>0$ for $c<c^{\ast}$ and $S-B(c)<0$ for $c>c^{\ast}$. Peano's theorem gives local solutions because $B$ is continuous. Uniqueness holds because two solutions satisfy $\tfrac{d}{dt}(c_1-c_2)^2=-\tfrac{2}{V}(c_1-c_2)\bigl(B(c_1)-B(c_2)\bigr)\le0$, as $B$ is nondecreasing. A solution cannot cross $c^{\ast}$, is monotone, and stays between $c(0)$ and $c^{\ast}$, so it continues to all $t\ge0$ and converges to an equilibrium, which can only be $c^{\ast}$. Item 4 linearizes $\dot c=(S-B(c))/V$ at $c^{\ast}$. Only monotone burial is used; the saturation-state page enters only through the example.

## Sources

- W. S. Broecker and T.-H. Peng, The role of CaCO3 compensation in the glacial to interglacial atmospheric CO2 change, Global Biogeochem. Cycles 1 (1987), 15–29, [DOI:10.1029/GB001i001p00015](https://doi.org/10.1029/GB001i001p00015)
- D. Archer, H. Kheshgi, and E. Maier-Reimer, Dynamics of fossil fuel CO2 neutralization by marine CaCO3, Global Biogeochem. Cycles 12 (1998), 259–276, [DOI:10.1029/98GB00744](https://doi.org/10.1029/98GB00744)
- J. L. Sarmiento and N. Gruber, Ocean Biogeochemical Dynamics, Princeton University Press (2006), Section 9.5

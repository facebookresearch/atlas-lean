# Growth function of flux fractions

For a mass fraction matrix $M$, a turnover-time function
$\tau$, the protein row $a$, the ribosome $r$, density $\rho$, environment $x$ and flux fractions
$f$, $\mathrm{growthFunction}(M,\tau,a,r,\rho,x,f)$ is
$M_{ar}f_r/(f\cdot\mathrm{fractionTurnover}(M,\tau,\rho,x,f))$; real division gives $0$ where the
denominator vanishes.

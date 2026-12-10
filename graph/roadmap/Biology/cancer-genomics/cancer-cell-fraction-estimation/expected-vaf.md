# Expected VAF

For a variant of multiplicity $m$ (`multiplicity`) and clonal copy number $C$, real purity
parameter $\rho$ and logit $\omega$, the model variant allele fraction is
$\theta=\operatorname{sigmoid}(\omega)\,m/(\rho C+2(1-\rho))$, where
$\operatorname{sigmoid}(\omega)=1/(1+e^{-\omega})$. There is no extra factor of $\rho$ in the
numerator. Division by zero gives $0$; even for $0\lt \rho\le1$, the result can exceed $1$.

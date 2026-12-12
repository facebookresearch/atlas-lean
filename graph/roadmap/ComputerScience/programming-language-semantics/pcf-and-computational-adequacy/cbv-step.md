# Call-by-value reduction step of PCF

Write $\underline{n}$ for the numeral
$\mathrm{succ}^n\,\mathrm{zero}$, and $b[a]$ for the result of substituting the closed term $a$
for the bound variable of an abstraction body $b$. A value is an abstraction or a numeral.
One-step call-by-value reduction $t \to_v t'$ between closed PCF terms of the same type is the
least relation closed under these rules: $f\,a \to_v f'\,a$ whenever $f \to_v f'$;
$f\,a \to_v f\,a'$ whenever $f$ is a value and $a \to_v a'$; $(\lambda b)\,a \to_v b[a]$ whenever
$a$ is a value; $\mathrm{succ}\,t \to_v \mathrm{succ}\,t'$, $\mathrm{pred}\,t \to_v
\mathrm{pred}\,t'$ and $\mathrm{ifz}\,t\,s_1\,s_2 \to_v \mathrm{ifz}\,t'\,s_1\,s_2$ whenever
$t \to_v t'$; $\mathrm{pred}\,\mathrm{zero} \to_v \mathrm{zero}$ and
$\mathrm{pred}\,\underline{n+1} \to_v \underline{n}$ for every natural number $n$;
$\mathrm{ifz}\,\mathrm{zero}\,s_1\,s_2 \to_v s_1$ and
$\mathrm{ifz}\,\underline{n+1}\,s_1\,s_2 \to_v s_2$ for every natural number $n$;
$\mathrm{fix}\,t \to_v \mathrm{fix}\,t'$ whenever $t \to_v t'$; and
$\mathrm{fix}\,(\lambda b) \to_v b[\mathrm{fix}\,(\lambda b)]$ for every abstraction body $b$.

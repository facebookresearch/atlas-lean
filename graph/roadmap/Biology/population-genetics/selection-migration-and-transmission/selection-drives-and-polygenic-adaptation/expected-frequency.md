# Continuous-time decay of linked introgressed ancestry

A neutral allele $a$, introgressed
at frequency $f_a(0)$, sits $L$ base pairs from a deleterious allele with selection coefficient
$s > 0$, and the recombination rate is $r$ per base pair per generation. At admixture the
deleterious allele is fixed in the donor and absent from the recipient, so every introgressed copy
of $a$ is linked to it. The linkage breaks at a random time $\tau$ with values in $[0, \infty]$,
defined on a probability space, with $P(\tau > t) = e^{-rLt}$ for every $t \ge 0$: an exponential
time of rate $rL$, equal to $\infty$ almost surely when $rL = 0$. While linked, the frequency of $a$
decays at rate $s$, and once recombination moves $a$ onto a recipient background it stays
constant, so after $T \ge 0$ generations it is $f_a(0)\,e^{-s\min(\tau, T)}$. Its expectation
$f_a(T)$ satisfies

$$f_a(T) = f_a(0)\left(e^{-rLT}e^{-sT} + \int_0^T rL\,e^{-rLt}e^{-st}\,dt\right)
= f_a(0)\,\frac{rL + s\,e^{-T(rL+s)}}{rL + s},$$

and $f_a(T) \to f_a(0)\,rL/(rL + s)$ as $T \to \infty$. Harris and Nielsen, *The genetic cost of
Neanderthal introgression*, Genetics 203 (2016), 881–891, give these two expressions (Equations
1–2), and in the paragraph after them read the sum of the two terms of Equation 1 as the expected
reduction in the frequency of $a$, marginalized over the time $a$ stays linked to the deleterious
allele.

If instead the deleterious allele has frequency $f_N$ in the donor and $f_H$ in the recipient
before admixture, Harris and Nielsen give the formula below without a derivation. In the linear
model used here, chosen so that the formula holds exactly, the model's value after $T$
generations is $f_a(0)(1 - f_N + f_H) + (f_N - f_H)\,f_a(0)\,e^{-s\min(\tau, T)}$: the term
$(f_N - f_H)\,f_a(0)$ decays as the linked frequency above, and the rest stays constant. For all
real $f_N$ and $f_H$, its expectation is

$$f_a(0)\left(1 - f_N + f_H + (f_N - f_H)\,\frac{rL + s\,e^{-T(rL+s)}}{rL + s}\right).$$

The value is a frequency only where it lies in $[0, 1]$. When $0 \le f_H \le f_N \le 1$ and
$0 \le f_a(0) \le 1$, it splits the initial frequency into a linked part $(f_N - f_H)\,f_a(0)$
and a free part, and it lies between $f_a(0)(1 - f_N + f_H)$ and $f_a(0)$. When $f_H > f_N$ and
$f_a(0) > 0$, the linked term is negative and the value is at least $f_a(0)$; it can exceed $1$,
so there it need not be a frequency.

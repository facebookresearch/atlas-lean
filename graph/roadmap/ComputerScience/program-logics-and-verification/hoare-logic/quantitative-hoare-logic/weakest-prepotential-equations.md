# Equations for the weakest prepotential

Let $Q$ be any potential on integer states with values in $\mathbb N\cup\{\infty\}$. Write $\mathrm{wp}(c,Q)$ for the weakest prepotential of command $c$ with postpotential $Q$. Let $c,c_1,c_2$ range over IMP commands, $x$ over variables, $a$ over arithmetic expressions, $b$ over Boolean expressions and $s$ over states. Write $s[x\mapsto a(s)]$ for the update of $x$ to the value of $a$ in $s$, and $b(s)$ for the truth value of $b$ in $s$. With $L=\mathtt{while}\ b\ \mathtt{do}\ c$ and $\infty+1=\infty$, the following equations hold:

$$
\begin{aligned}
\mathrm{wp}(\mathtt{skip},Q)(s) &= Q(s)+1,\\
\mathrm{wp}(x:=a,Q)(s) &= Q(s[x\mapsto a(s)])+1,\\
\mathrm{wp}(c_1;c_2,Q) &= \mathrm{wp}(c_1,\mathrm{wp}(c_2,Q)),\\
\mathrm{wp}(\mathtt{if}\ b\ \mathtt{then}\ c_1\ \mathtt{else}\ c_2,Q)(s)
&=\begin{cases}
\mathrm{wp}(c_1,Q)(s)+1 & \text{if } b(s),\\
\mathrm{wp}(c_2,Q)(s)+1 & \text{otherwise},
\end{cases}\\
\mathrm{wp}(L,Q)(s)
&=\begin{cases}
\mathrm{wp}(c,\mathrm{wp}(L,Q))(s)+1 & \text{if } b(s),\\
Q(s)+1 & \text{otherwise}.
\end{cases}
\end{aligned}
$$

## Depends on

- [Timed big-step semantics of IMP with integer states](big-step-semantics-of-imp-with-execution-time.md)
- [Potentials over integer states](potential.md)
- [Weakest prepotential of a timed IMP command](weakest-prepotential.md)

## Proof depends on

- [Determinism of timed IMP execution](timed-execution-determinism.md)

## Sources

- M. P. L. Haslbeck, *Verified Quantitative Analysis of Imperative Algorithms*, doctoral dissertation, Technische Universität München, 2021, <https://mediatum.ub.tum.de/doc/1596032/1596032.pdf>, Section 2.3, p. 17, Lemma 9.
- M. P. L. Haslbeck and T. Nipkow, "Hoare Logics for Time Bounds", *Archive of Formal Proofs*, 2018, [release of February 6, 2026](https://isa-afp.org/release/afp-Hoare_Time-2026-02-06.tar.gz), `Quant_Hoare`, Section 5.4 (`wp2_Skip`, `wp2_Assign`, `wp2_Seq`, `wp2_If`, `wp2While`).

# Glucose and insulin rates in the oral glucose tolerance test

In the model of Contreras and colleagues, glucose absorbed from the intestine has two effects: it enters the blood
and it strengthens the signal for insulin secretion through the incretin hormones. The model represents glucagon
indirectly through glucose release by the liver.

**Definition.** At time $t\ge 0$ after oral glucose intake, let $S,J,L\ge 0$ be the amounts of glucose in the
stomach, jejunum and ileum. Let $G>0$ and $I\ge 0$ be the blood glucose and insulin concentrations. All variables
and parameters are real. Use the following positive parameter ranges for this rate law:

- $k_{js},k_{jl}$ for stomach emptying and transfer out of the jejunum, $\tau$ for the transit time to the ileum,
  and $k_{gj},k_{gl}$ for absorption from the jejunum and ileum;
- $\eta$ for glucose bioavailability, $k_{xg},k_{xgi}$ for insulin-independent and insulin-dependent uptake,
  and $k_\lambda,k_2$ for hepatic glucose production;
- $G_b,I_b$ for basal glucose and insulin, $f_{gj}$ for the incretin contribution per unit of absorption,
  $k_{xi}$ for insulin removal, and $\beta,\gamma$ for the half-saturation ratio and Hill exponent.

Let $J(s)$ denote the jejunal amount at time $s\ge 0$. The delayed input $\phi$ and the total absorption rate $A$ are

$$
\phi(t)=\begin{cases}0 & t<\tau,\\ J(t-\tau) & t\ge\tau,\end{cases}
\qquad A=k_{gj}J+k_{gl}L.
$$

Write $P$ for the hepatic production law, $\widetilde G$ for the glucose signal including the incretin effect,
and $H$ for the [Hill response](../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) to a positive ratio $z$:

$$
P(G)=\frac{k_\lambda}{k_2+G},\qquad
\widetilde G=G+f_{gj}A,\qquad H(z)=\frac{z^\gamma}{\beta^\gamma+z^\gamma}.
$$

The model assigns the following five instantaneous rates to the current state and delayed input:

$$
\begin{aligned}
\dot S&=-k_{js}S,\\
\dot J&=k_{js}S-(k_{gj}+k_{jl})J,\\
\dot L&=k_{jl}\phi(t)-k_{gl}L,\\
\dot G&=-(k_{xg}+k_{xgi}I)G+P(G)+\eta A,\\
\dot I&=k_{xi}I_b\left[(1+\beta^\gamma)H(\widetilde G/G_b)-I/I_b\right].
\end{aligned}
$$

This defines the rates, not an initial-value problem or a fit to measurements.

## Depends on

- [Hill response function](../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

- [Real powers of a positive number are positive](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md)

## Sources

- S. Contreras, D. Medina-Ortiz, C. Conca and Á. Olivera-Nappa, *A Novel Synthetic Model of the Glucose-Insulin System for Patient-Wise Inference of Physiological Parameters From Small-Size OGTT Data*, Frontiers in Bioengineering and Biotechnology 8 (2020), 195, [PMC7083079.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7083079/), Results, Figure 2, equations (1)–(5), (8)–(9) and the model summary. Equation (9) is written here with the Hill argument normalized by basal glucose.

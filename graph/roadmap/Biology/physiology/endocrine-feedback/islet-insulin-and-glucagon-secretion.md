# Steady insulin and glucagon secretion in pancreatic islets

Brown and Tzanakakis model how each hormone affects secretion of the other within an islet. Their steady-state
model takes the surrounding concentrations as inputs. It describes secretion in isolated islets, not the subsequent
change in blood glucose.

**Definition.** Take four nonnegative real signals: $X_{gB}$ and $X_{gA}$ for glucose in beta and alpha cells,
$X_G$ for glucagon in beta cells and $X_I$ for insulin in alpha cells. The steady signal for a substance is its
concentration divided by its positive basal concentration. The map keeps the two cells' glucose signals as
separate arguments.

For each label $j\in\{GB,gB,IA,I,G\}$ take a half-saturation constant $h_j>0$ and exponent $n_j>0$, and write
$H_j(s)=s^{n_j}/(h_j^{n_j}+s^{n_j})$ for the [Hill response](../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)
at $s\ge 0$, with $0^{n_j}=0$. Here $G$ in a label denotes glucagon, not glucose.
Take positive background signals $X_{B0},X_{A0}$, a positive glucagon gain $m_{GB}$, an inhibitable fraction
$0\le m_g\le 1$ of the alpha cell's glucose signal, and maximal mass secretion rates $m_I,m_G>0$.
All quantities are real; these domains restrict the model to nonnegative concentrations and positive scales.

The beta cell adds a glucose-dependent contribution from glucagon. The alpha cell subtracts a contribution from
insulin that acts on both the glucose signal and the background. Their respective net signals are

$$
\begin{aligned}
X_B&=X_{gB}+m_{GB}H_{GB}(X_G)H_{gB}(X_{gB})+X_{B0},\\
X_A&=X_{gA}-(m_g X_{gA}+X_{A0})H_{IA}(X_I)+X_{A0}.
\end{aligned}
$$

The secretion map returns the insulin and glucagon mass rates, in that order:

$$
(X_{gB},X_{gA},X_G,X_I)\longmapsto (R_I,R_G)=\bigl(m_I H_I(X_B),\ m_G H_G(X_A)\bigr).
$$

## Depends on

- [Hill response function](../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

- [Real powers of a positive number are positive](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md)

## Sources

- A. Brown and E. S. Tzanakakis, *Mathematical modeling clarifies the paracrine roles of insulin and glucagon on the glucose-stimulated hormonal secretion of pancreatic alpha- and beta-cells*, Frontiers in Endocrinology 14 (2023), 1212749, [PMC10461634.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC10461634/), §2.1.1, equations (1)–(4) and signal normalization; §3.1, Figure 2 and Table 1; Appendix, derivations of (3) and (4).

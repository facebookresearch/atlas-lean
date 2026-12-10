# Steady-state free-drug partition law

In the free-drug compartment model, steady-state mass balance determines the unbound brain-to-plasma partition coefficient from influx, efflux and brain metabolism. Reversible tissue binding contributes no net flux when its bound pool is also stationary.

Let $V_p,V_T,L_F>0$ be the brain plasma volume, extravascular tissue volume and free capillary-plasma drug concentration. Let $L_M\geq 0$ be the free extravascular drug concentration. The volumes use the same volume-per-tissue-mass units, and the two concentrations use the same concentration units.

Let $K_3,K_4,K_{\mathrm{met}}\geq 0$ be the first-order influx, efflux and brain-metabolism rate constants, with $K_4+K_{\mathrm{met}}>0$. Let $J\in\mathbb R$ denote net transfer from the free tissue pool to the reversibly bound tissue pool, in drug-amount-per-tissue-mass-per-time units. In this brain-side model the bound pool exchanges drug only with the free pool. Assume the free and bound pools are both stationary, with balances

$$0=K_3V_pL_F-(K_4+K_{\mathrm{met}})V_TL_M-J,
\qquad 0=J.$$

Then the [unbound brain-to-plasma partition coefficient](unbound-brain-to-plasma-partition-coefficient.md) satisfies

$$K_{p,uu}=\frac{K_3V_p}{(K_4+K_{\mathrm{met}})V_T}.$$

## Depends on

- [Unbound brain-to-plasma partition coefficient](unbound-brain-to-plasma-partition-coefficient.md)

## Proof depends on

- [Unbound brain-to-plasma partition coefficient](unbound-brain-to-plasma-partition-coefficient.md)

## Derivation

Hammarlund-Udenaes et al. (2008), Equations (4)–(7), state the steady-state mass balance of the unbound brain pool with influx clearance $CL_{\mathrm{in}}$, total brain outflow clearance $CL_{\mathrm{out}}$ (including BBB efflux and brain metabolism), and an equilibrated peripheral compartment, giving $K_{p,uu}=CL_{\mathrm{in}}/CL_{\mathrm{out}}$ independent of reversible tissue partitioning. Pardridge (2022), Section 11.1, Figure 19A and Equation (2), specifies the corresponding brain-side pool rates with $CL_{\mathrm{in}}=K_3V_p$ and $CL_{\mathrm{out}}=(K_4+K_{\mathrm{met}})V_T$ (and displays the solved ratio rather than the balance equations). Substituting $J=0$ into the assumed free-pool balance and dividing by the positive quantity $(K_4+K_{\mathrm{met}})V_TL_F$ gives the displayed formula; this is an algebraic consequence of those balances, not a claim that free-pool stationarity alone implies binding equilibrium.

The PMC MathML for Equation (2) has mismatched delimiters. The denominator grouping $(K_4+K_{\mathrm{met}})V_T$ used here follows the source's stated reduction to Equation (3), with $PS_{\mathrm{influx}}=K_3V_p$ and $PS_{\mathrm{efflux}}=K_4V_T$.

The parameters may include zero influx. The assumptions exclude zero plasma concentration and zero total tissue clearance, where the displayed quotient law does not define the conventional concentration ratio from the rates.

## Sources

- M. Hammarlund-Udenaes, M. Fridén, S. Syvänen and A. Gupta, "On the rate and extent of drug delivery to the brain", *Pharmaceutical Research* 25(8) (2008) 1737–1750, Section "Extent of Drug Concentration Equilibration between Brain and Blood", Equations (4)–(7), <https://doi.org/10.1007/s11095-007-9502-2> (PMC2469271).
- W. M. Pardridge, "A historical review of brain drug delivery", *Pharmaceutics* 14(6) (2022) 1283, Section 11.1, Figure 19 and Equation (2), <https://doi.org/10.3390/pharmaceutics14061283> (PMC9229021).

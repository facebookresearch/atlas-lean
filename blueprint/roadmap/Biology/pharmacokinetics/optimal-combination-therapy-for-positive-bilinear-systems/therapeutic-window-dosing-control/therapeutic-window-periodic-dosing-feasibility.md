# Therapeutic-window feasibility under periodic bolus dosing

In a linear one-compartment periodic bolus regimen, there exists a maintenance dose keeping steady-state drug concentrations inside a prescribed therapeutic window throughout the dosing interval if and only if the dosing interval does not exceed $k^{-1} \ln(C_{\max}^* / C_{\min}^*)$.

**Theorem.** Consider a linear one-compartment periodic bolus schedule with volume $V > 0$, elimination rate $k > 0$, dosing interval $\tau > 0$ and prescribed concentration window $[C_{\min}^*, C_{\max}^*]$ with $0 < C_{\min}^* < C_{\max}^*$. For a maintenance bolus dose $D$, the [periodic steady-state concentration profile](steady-state-conc.md) over a dosing cycle $u \in [0, \tau)$ is

$$C_{\mathrm{ss}}(u) = \frac{D / V}{1 - e^{-k\tau}}\,e^{-k u}.$$

**1. (Necessary and sufficient interval bound.)** There exists a positive maintenance dose $D > 0$ such that $C_{\min}^* \le C_{\mathrm{ss}}(u) \le C_{\max}^*$ for all $u \in [0, \tau)$ if and only if

$$\tau \le \tau_{\max} := \frac{1}{k}\,\ln\Bigl(\frac{C_{\max}^*}{C_{\min}^*}\Bigr).$$

**2. (Exact feasible dose interval.)** Whenever $0 < \tau \le \tau_{\max}$, the set of all feasible maintenance doses $D > 0$ is the nonempty closed interval

$$V\,C_{\min}^*\bigl(e^{k\tau} - 1\bigr) \le D \le V\,C_{\max}^*\bigl(1 - e^{-k\tau}\bigr),$$

which collapses to the unique dose $D^* = V(C_{\max}^* - C_{\min}^*)$ at $\tau = \tau_{\max}$.

## Sources

- M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics: Concepts and Applications*, 4th ed., Lippincott Williams & Wilkins (2011), Chapter 11 (maximum dosing interval $\tau_{\max}$ and maintenance dose bounds for a therapeutic window), <https://www.worldcat.org/oclc/641536410>.
- M. Gibaldi and D. Perrier, *Pharmacokinetics*, 2nd ed., Marcel Dekker (1982), Chapter 3, <https://www.worldcat.org/oclc/8430431>.

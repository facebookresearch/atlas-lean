# Polychromatic deviation from Beer's law

When a detector measures the summed power of two wavelengths at which an analyte has molar absorptivities $\varepsilon'$ and $\varepsilon''$, the measured absorbance reduces to Beer's law when $\varepsilon' = \varepsilon''$ and is strictly smaller than $\varepsilon' b C$ whenever $\varepsilon' > \varepsilon''$ and $C > 0$.

**Setting.** Consider a polychromatic beam consisting of two wavelengths with fixed positive incident powers $P_0' > 0$ and $P_0'' > 0$ passing through a sample of path length $b > 0$ containing a single analyte at concentration $C \ge 0$ with molar absorptivities $\varepsilon', \varepsilon'' \ge 0$ at the two wavelengths. Suppose each wavelength independently obeys the [Beer–Lambert law](beer-lambert-law.md), $P_T' = P_0'\,10^{-\varepsilon' b C}$ and $P_T'' = P_0''\,10^{-\varepsilon'' b C}$, and the detector records total incident power $P_0' + P_0''$ and total transmitted power $P_T' + P_T''$, defining measured absorbance $A(C) = -\log_{10}\big((P_T' + P_T'')/(P_0' + P_0'')\big)$.

**Lemma.**

1. *Two-wavelength absorbance formula.* For every $C \ge 0$,

    $$
    A(C) = -\log_{10}\frac{P_0'\,10^{-\varepsilon' b C} + P_0''\,10^{-\varepsilon'' b C}}{P_0' + P_0''}.
    $$

2. *Equal absorptivities.* If $\varepsilon' = \varepsilon'' = \varepsilon$, then $A(C) = \varepsilon b C$ for every $C \ge 0$.

3. *Negative deviation for unequal absorptivities.* If $\varepsilon' > \varepsilon''$ and $C > 0$, then $A(C) < \varepsilon' b C$.

## Depends on

- [Beer–Lambert law and additivity of absorbance](beer-lambert-law.md)

## Proof depends on

- [Beer–Lambert law and additivity of absorbance](beer-lambert-law.md)

## Sources

- D. Harvey, *Instrumental Analysis* (textbook lecture notes, page modified 2023-02-22), Section 13.2 "Beer's Law" (<https://chem.libretexts.org/Bookshelves/Analytical_Chemistry/Instrumental_Analysis_%28LibreTexts%29/13:_Introduction_to_Ultraviolet_Visible_Absorption_Spectrometry/13.02:_Beer's_Law>): subsection "Instrumental Limitations to Beer's Law", Eq. IL1 together with the single-wavelength relation $P_T = P_0\,10^{-\varepsilon b C}$ and the paragraph following Eq. IL2 (reduction to $A = \varepsilon b C$ when $\varepsilon' = \varepsilon''$ and smaller-than-expected absorbance when $\varepsilon' > \varepsilon''$).

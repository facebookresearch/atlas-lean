# Nitrogen balance and the protein requirement

Nitrogen balance is nitrogen intake minus nitrogen lost in urine, feces and other routes. Nitrogen balance studies take the intake at which balance is zero as the nitrogen requirement; multiplying by $6.25$, the factor for protein that is $16\%$ nitrogen, turns it into a protein requirement, so $105$ mg N/kg/day is about $0.66$ g protein/kg/day.

The object consists of a balance function and a protein mass conversion function, specified together by the defining conditions below.

**Setting.** Amounts are per kilogram of body weight per day. All amounts are real numbers; no sign restriction is imposed on $U$ or $F$. $I\ge0$ is nitrogen intake, $U$ and $F$ are nitrogen lost in urine and feces, and $M\ge0$ is the miscellaneous nitrogen loss (sweat, hair and other routes). The _nitrogen balance_ is

$$
B=I-(U+F+M).
$$

The _nitrogen requirement_ is the intake at which $B=0$, determined in a study from a regression equation derived from individual intake and excretion data. Protein is taken to be $16\%$ nitrogen by mass, so a protein mass is $6.25$ times its nitrogen mass. Nitrogen and protein masses use the same mass units. Decimal values are exact; “about” means absolute error strictly below $0.005$ grams.

**Statement.**

1. $B=0$ exactly when intake equals total loss, $I=U+F+M$; $B>0$ when intake is larger and $B<0$ when it is smaller.
2. A real nitrogen amount $N$ corresponds to the protein amount $6.25\,N$, since $1/0.16=6.25$; equivalently, for real masses $N$ and $P$, $0.16P=N$ exactly when $P=6.25N$. An average nitrogen requirement of $105$ mg N/kg/day corresponds to $656.25$ mg, exactly $0.65625$ g and about $0.66$ g, of protein per kg per day, and $104.2$ mg N/kg/day to $651.25$ mg, exactly $0.65125$ g and about $0.65$ g.

The page states a bookkeeping definition and its arithmetic. It makes no claim about what intake a given person needs or about protein quality.

## Sources

- D. Suzuki, K. Hayamizu, C. Uno, Y. Hasegawa, M. Kuwahata, Y. Kido and Y. Suzuki, *Nitrogen requirements in healthy adults: a systematic review and meta-analysis of nitrogen balance studies*, Nutrients 17(16) (2025) 2615, <https://doi.org/10.3390/nu17162615>: abstract (31 studies, 395 individuals, overall mean nitrogen requirement 104.2 mg N/kg/day); Section 2.5, "Nitrogen requirement" (requirement as the intake giving zero balance from a regression equation; miscellaneous losses imputed as 4.8 mg N/kg/day in temperate and 11 mg N/kg/day in tropical regions); Introduction (WHO/FAO/UNU average requirement 105 mg N/kg/day); Discussion (protein reference value calculated by multiplying 105 mg N/kg/day by 6.25, assuming 16% of protein is nitrogen).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 27, "Nutrition: Overview and Macronutrients", Section VII.B, "Nitrogen balance".

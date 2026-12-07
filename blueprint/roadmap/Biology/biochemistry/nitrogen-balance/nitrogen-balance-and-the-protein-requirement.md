# Nitrogen balance and the protein requirement

Nitrogen balance is nitrogen intake minus nitrogen lost in urine, feces and other routes. When measured losses rise linearly with intake at a slope below one, balance is zero at a single intake, which nitrogen balance studies take as the nitrogen requirement; multiplying by $6.25$, the factor for protein that is $16\%$ nitrogen, turns it into a protein requirement, so $105$ mg N/kg/day is about $0.66$ g protein/kg/day.

**Setting.** Amounts are per kilogram of body weight per day. $I\ge0$ is nitrogen intake, $U$ and $F$ are nitrogen lost in urine and feces, and $M\ge0$ is the miscellaneous nitrogen loss (sweat, hair and other routes). The *nitrogen balance* is

$$
B=I-(U+F+M).
$$

In a study, $U+F$ is measured at several intakes and fitted by a line $U+F=\alpha+\beta I$ with $\alpha>0$ and $0<\beta<1$, while $M$ is taken as a fixed value. The *nitrogen requirement* $I^*$ is the intake at which $B=0$ on that line. Protein is taken to be $16\%$ nitrogen by mass, so a protein mass is $6.25$ times its nitrogen mass.

**Statement.**

1. $B=0$ exactly when intake equals total loss, $I=U+F+M$; $B>0$ when intake is larger and $B<0$ when it is smaller.
2. On the fitted line, $B=(1-\beta)I-(\alpha+M)$, which is strictly increasing in $I$, and

    $$
    I^*=\frac{\alpha+M}{1-\beta}.
    $$

    $B>0$ exactly when $I>I^*$.
3. Raising the assumed miscellaneous loss from $M$ to $M+\Delta$ raises $I^*$ by $\Delta/(1-\beta)$, which is more than $\Delta$.
4. A nitrogen amount $N$ corresponds to the protein amount $6.25\,N$, since $1/0.16=6.25$. An average nitrogen requirement of $105$ mg N/kg/day corresponds to $656.25$ mg, about $0.66$ g, of protein per kg per day, and $104.2$ mg N/kg/day to $651.25$ mg, about $0.65$ g.

The page states a bookkeeping definition and its arithmetic. It makes no claim about what intake a given person needs, about protein quality, or about how well a straight line fits real data.

## Context

Protein nutrition. The source is a 2025 systematic review and meta-analysis of nitrogen balance studies in healthy adults. It describes the method used here: the nitrogen requirement is the intake at which nitrogen balance is zero, found from a regression of excretion on intake, with miscellaneous losses imputed as $4.8$ mg N/kg/day in temperate and $11$ mg N/kg/day in tropical regions when they were not measured. It reports an overall mean requirement of $104.2$ mg N/kg/day, cites the WHO/FAO/UNU average requirement of $105$ mg N/kg/day, and states that protein reference values are calculated by multiplying $105$ mg N/kg/day by $6.25$, assuming that protein is $16\%$ nitrogen. Items 2–4 are computed here; they are not quoted from the source. With the two imputed values, item 3 gives a shift of $6.2/(1-\beta)$ mg N/kg/day between climates for the same fitted line.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Item 1.* $B$ is intake minus total loss, so its sign is the sign of $I-(U+F+M)$.

*Item 2.* Substituting $U+F=\alpha+\beta I$ gives $B=I-\alpha-\beta I-M=(1-\beta)I-(\alpha+M)$. Since $1-\beta>0$, $B$ is strictly increasing in $I$ and is zero exactly at $I=(\alpha+M)/(1-\beta)$.

*Item 3.* $I^*$ is affine in $M$ with slope $1/(1-\beta)>1$ because $0<1-\beta<1$.

*Item 4.* $1/0.16=6.25$. $105\times6.25=656.25$ and $104.2\times6.25=651.25$ mg, which are $0.656$ and $0.651$ g.

## Sources

- D. Suzuki, K. Hayamizu, C. Uno, Y. Hasegawa, M. Kuwahata, Y. Kido and Y. Suzuki, *Nitrogen requirements in healthy adults: a systematic review and meta-analysis of nitrogen balance studies*, Nutrients 17(16) (2025) 2615, <https://doi.org/10.3390/nu17162615>: abstract (31 studies, 395 individuals, overall mean nitrogen requirement 104.2 mg N/kg/day); Section 2.5, "Nitrogen requirement" (requirement as the intake giving zero balance from a regression equation; miscellaneous losses imputed as 4.8 mg N/kg/day in temperate and 11 mg N/kg/day in tropical regions); Introduction (WHO/FAO/UNU average requirement 105 mg N/kg/day); Discussion (protein reference value calculated by multiplying 105 mg N/kg/day by 6.25, assuming 16% of protein is nitrogen).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 27, "Nutrition: Overview and Macronutrients", Section VII.B, "Nitrogen balance".

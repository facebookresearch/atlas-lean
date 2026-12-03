# Friedewald estimate of LDL cholesterol

The Friedewald equation estimates the cholesterol carried by low-density lipoprotein (LDL) in a fasting blood sample from three routine measurements: total cholesterol minus HDL cholesterol minus one fifth of the triacylglycerol, all in mg/dL. The triacylglycerol term stands in for the cholesterol carried by very-low-density lipoprotein (VLDL), on the assumption that VLDL carries five parts triacylglycerol to one part cholesterol.

**Definition.** Let $C$, $H$ and $T$ be the total cholesterol, the HDL cholesterol and the triacylglycerol (triglyceride) concentrations of a fasting plasma or serum sample, each in mg/dL. For a ratio $r>0$, read as triacylglycerol to cholesterol in VLDL, set

$$L_r=C-H-\frac{T}{r}.$$

The *Friedewald estimate* of LDL cholesterol is $L_5=C-H-T/5$. Its last term, $T/5$, is the estimate of VLDL cholesterol that the ratio $r=5$ gives.

## Context

Undergraduate biochemistry and clinical chemistry. The estimate lets LDL cholesterol be reported from a standard lipid profile without separating the lipoproteins in an ultracentrifuge. The ratio of 5 is an assumption, not a constant of nature: Martin and colleagues note that the triglyceride to VLDL cholesterol ratio varies between people and across the range of triglyceride and cholesterol levels, that the mean ratio ranged from 5.2 to 8.9 across clinics in the Lipid Research Clinics Prevalence Study, and that Friedewald and colleagues themselves noted that dividing triglycerides by 5 does not give an accurate VLDL cholesterol. The page defines the estimate only; it makes no claim about how close it is to a measured LDL cholesterol.

## Depends on

None.

## Proof depends on

None.

## Expansion

$L_r$ is the cholesterol left after removing the HDL cholesterol and the VLDL cholesterol estimate $T/r$ from the total. For fixed $C$, $H$ and $T>0$ it increases with $r$, and

$$L_r-L_5=T\left(\frac15-\frac1r\right).$$

So if a sample's true ratio is $r>5$, the Friedewald value is below $L_r$ by $T(1/5-1/r)$, a gap that grows with $T$. For example, with $T=200$ mg/dL and $r=8$ the gap is $200\cdot(1/5-1/8)=15$ mg/dL.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 18, "Cholesterol, Lipoprotein, and Steroid Metabolism", Section VI.A, "Composition": the cholesterol content of plasma lipoproteins is routinely measured in fasting blood, and the Friedewald equation, LDL-C $=$ total C $-$ HDL-C $-$ TAG/5, is used to calculate LDL-C once total cholesterol, HDL and TAG are measured in serum; the formula assumes that the TAG to cholesterol ratio in VLDL is 5:1.
- W. T. Friedewald, R. I. Levy and D. S. Fredrickson, "Estimation of the concentration of low-density lipoprotein cholesterol in plasma, without use of the preparative ultracentrifuge", *Clinical Chemistry* 18(6) (1972) 499–502, PMID 4337382. The original paper; the formula and its assumption are as quoted by Martin and colleagues below.
- S. S. Martin et al., "Comparison of a novel method vs the Friedewald equation for estimating low-density lipoprotein cholesterol levels from the standard lipid profile", *JAMA* 310(19) (2013) 2061–2068, <https://doi.org/10.1001/jama.2013.280532>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC4226221/>, introduction: the Friedewald equation estimates LDL-C as total cholesterol minus HDL-C minus triglycerides/5 in mg/dL, based on an analysis of 448 patients; the last term assumes a fixed triglyceride to VLDL-C ratio of 5:1; the ratio varies, with clinic means from 5.2 to 8.9 in the Lipid Research Clinics Prevalence Study; Friedewald and colleagues noted that dividing triglycerides by 5 does not give an accurate VLDL-C.

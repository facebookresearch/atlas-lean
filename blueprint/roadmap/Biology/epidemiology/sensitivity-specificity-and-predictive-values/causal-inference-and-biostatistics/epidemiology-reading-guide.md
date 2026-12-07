# Causal estimands with competing events: total effects, elimination effects and doubly robust estimation

With competing events, the first decision in a causal analysis is which counterfactual risk is the target. Under baseline assignment $a$ and no loss to follow-up, let $(T^a,J^a)$ record the time and type of the first event. The risk of the target event without eliminating the competing event is $F_1^a(t)=\Pr(T^a\le t,J^a=1)$, and $F_1^1(t)-F_1^0(t)$ is a total effect. A different risk, $G_1^a(t)$, refers to a world in which an additional well-defined intervention prevents the competing event, and $G_1^1(t)-G_1^0(t)$ is a controlled direct effect for that elimination [Risks with and without elimination of a competing event](../../chronic-disease-and-social-contagion/causal-risks-with-competing-events/risks-with-and-without-elimination.md). Treating competing events as censoring does not by itself define the elimination intervention or identify its effect, and contrasts of counterfactual hazards generally are not causal effects.

Total-effect risks obey simple bookkeeping. For two mutually exclusive causes of failure, the composite risk difference is the sum of the cause-specific risk differences, $F_{1\cup2}^1(t)-F_{1\cup2}^0(t)=(F_1^1(t)-F_1^0(t))+(F_2^1(t)-F_2^0(t))$, because within each treatment world the two cause-specific events partition the composite event [Composite risk differences add for mutually competing causes](../../chronic-disease-and-social-contagion/causal-risks-with-competing-events/additivity-of-composite-risk-differences.md). No independence between the causes is assumed, and the identity holds on the risk-difference scale, not for hazard ratios. A reduction in risk of one cause can thus be offset, exactly and visibly, by an increase in risk of the competing cause.

Once an estimand has been identified as a functional of the observed data, for example under no unmeasured confounding and positivity, estimation is a separate step. For outcomes missing at random with response probability $\pi_0(X)$ and outcome regression $m_0(X)$, the augmented inverse-probability-weighted functional satisfies $\psi(\pi,m)-\mathbb EY=\mathbb E[(\pi_0(X)-\pi(X))(m_0(X)-m(X))/\pi(X)]$, so it is unbiased if either working model is correct [Double robustness of the augmented inverse-probability-weighted estimator](doubly-robust-estimation/double-robustness-of-the-augmented-ipw-estimator.md). The working propensity must be bounded away from zero, since strict positivity alone can leave the weighted term without an expectation. Double robustness protects against one misspecified nuisance model; it does not repair the choice of the wrong estimand.

## Depends on

- [Risks with and without elimination of a competing event](../../chronic-disease-and-social-contagion/causal-risks-with-competing-events/risks-with-and-without-elimination.md)
- [Composite risk differences add for mutually competing causes](../../chronic-disease-and-social-contagion/causal-risks-with-competing-events/additivity-of-composite-risk-differences.md)
- [Double robustness of the augmented inverse-probability-weighted estimator](doubly-robust-estimation/double-robustness-of-the-augmented-ipw-estimator.md)

## Sources

- [A causal framework for classical statistical estimands in failure‐time settings with competing events](<https://doi.org/10.1002/sim.8471>), Sections 4.1–4.2, equations (5)–(8), (10) and (11); Sections 5–6 on censoring and identification; author abstract on hazard contrasts. Total and controlled direct effects as contrasts of different counterfactual risks, additivity of composite risk differences for competing causes, and the general failure of counterfactual hazard contrasts to be causal effects.
- [Doubly Robust Estimation in Missing Data and Causal Inference Models](<https://doi.org/10.1111/j.1541-0420.2005.00377.x>), author abstract (Summary). An estimator is doubly robust when it remains consistent if either the missingness or treatment-assignment model or the outcome model is correctly specified.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2003

- [Applying Linear Mixed-Effects Models to the Problem of Measurement Error in Epidemiologic Studies](<https://doi.org/10.1081/sac-120017500>). *Communications in Statistics - Simulation and Computation*.
- [The Identifiability of the Mixed Proportional Hazards Competing Risks Model](<https://doi.org/10.1111/1467-9868.00410>). *Journal of the Royal Statistical Society Series B (Statistical Methodology)*.
- [Consequences of exposure measurement error for confounder identification in environmental epidemiology](<https://doi.org/10.1002/sim.1541>). *Statistics in Medicine*.
- [Marginal Structural Models as a Tool for Standardization](<https://doi.org/10.1097/01.ede.0000081989.82616.7d>). *Epidemiology*.

### 2004

- [Revealing and Addressing Length Bias and Heterogeneous Effects in Frequency Case-Crossover Studies](<https://doi.org/10.1093/aje/kwh078>). *American Journal of Epidemiology*.
- [Weighted estimating equations for semiparametric transformation models with censored data from a case-cohort design](<https://doi.org/10.1093/biomet/91.2.305>). *Biometrika*.
- [Adjusting for differential proportions of second‐line treatment in cancer clinical trials. Part I: Structural nested models and marginal structural models to test and estimate treatment arm effects](<https://doi.org/10.1002/sim.1816>). *Statistics in Medicine*.
- [Analysis of longitudinal marginal structural models](<https://doi.org/10.1093/biostatistics/kxg041>). *Biostatistics*.
- [A Structural Approach to Selection Bias](<https://doi.org/10.1097/01.ede.0000135174.63482.43>). *Epidemiology*.
- [Improving the Efficiency of Relative-Risk Estimation in Case-Cohort Studies](<https://doi.org/10.1198/016214504000000584>). *Journal of the American Statistical Association*.

### 2005

- [Regression Modeling of Competing Risks Data Based on Pseudovalues of the Cumulative Incidence Function](<https://doi.org/10.1111/j.0006-341x.2005.031209.x>). *Biometrics*.
- [Case-crossover analyses of air pollution exposure data: referent selection strategies and their implications for bias](<https://doi.org/10.1097/01.ede.0000181315.18836.9d>). *Epidemiology (Cambridge, Mass.)*.
- [Doubly Robust Estimation in Missing Data and Causal Inference Models](<https://doi.org/10.1111/j.1541-0420.2005.00377.x>). *Biometrics*. Cited on the roadmap: [Double robustness of the augmented inverse-probability-weighted estimator](doubly-robust-estimation/double-robustness-of-the-augmented-ipw-estimator.md).
- [Efficient semiparametric estimation of haplotype-disease associations in case-cohort and nested case-control studies](<https://doi.org/10.1093/biostatistics/kxj021>). *Biostatistics*.

### 2007

- [Causal inference in longitudinal studies with history-restricted marginal structural models](<https://doi.org/10.1214/07-ejs050>). *Electronic Journal of Statistics*.
- [Haplotype‐Based Regression Analysis and Inference of Case–Control Studies with Unphased Genotypes and Measurement Errors in Environmental Exposures](<https://doi.org/10.1111/j.1541-0420.2007.00930.x>). *Biometrics*.

### 2008

- [An Approach to Checking Case-Crossover Analyses Based on Equivalence With Time-Series Methods](<https://doi.org/10.1097/ede.0b013e3181632c24>). *Epidemiology*.
- [Analysis of Case‐Control Age‐at‐Onset Data Using a Modified Case‐Cohort Method](<https://doi.org/10.1002/bimj.200710406>). *Biometrical Journal*.
- [Adjusting for selection bias in retrospective, case-control studies](<https://doi.org/10.1093/biostatistics/kxn010>). *Biostatistics*.
- [Instrumental Variables vs. Grouping Approach for Reducing Bias Due to Measurement Error](<https://doi.org/10.2202/1557-4679.1087>). *The International Journal of Biostatistics*.
- [Missing Confounding Data in Marginal Structural Models: A Comparison of Inverse Probability Weighting and Multiple Imputation](<https://doi.org/10.2202/1557-4679.1106>). *The International Journal of Biostatistics*.

### 2009

- [Case–Cohort Analysis with Accelerated Failure Time Model](<https://doi.org/10.1111/j.1541-0420.2008.01055.x>). *Biometrics*.
- [Correcting for multivariate measurement error by regression calibration in meta‐analyses of epidemiological studies](<https://doi.org/10.1002/sim.3530>). *Statistics in Medicine*.
- [Linear mixed models for replication data to efficiently allow for covariate measurement error](<https://doi.org/10.1002/sim.3713>). *Statistics in medicine*.
- [Breast Cancer Survival, Competing Risks and Mixture Cure Model: A Bayesian Analysis](<https://doi.org/10.1111/j.1467-985x.2009.00618.x>). *Journal of the Royal Statistical Society Series A (Statistics in Society)*.
- [Marginal hazards model for case-cohort studies with multiple disease outcomes](<https://doi.org/10.1093/biomet/asp059>). *Biometrika*.

### 2010

- [Assumptions of IV Methods for Observational Epidemiology](<https://doi.org/10.1214/09-sts316>). *Statistical Science*.
- [Semiparametric Bayesian Analysis of Nutritional Epidemiology Data in the Presence of Measurement Error](<https://doi.org/10.1111/j.1541-0420.2009.01309.x>). *Biometrics*.
- [Proportional Hazards Regression for the Analysis of Clustered Survival Data from Case-Cohort Studies](<https://doi.org/10.1111/j.1541-0420.2010.01445.x>). *Biometrics*.
- [Testing and Estimating Model-Adjusted Effect-Measure Modification Using Marginal Structural Models and Complex Survey Data](<https://doi.org/10.1093/aje/kwq244>). *American Journal of Epidemiology*.

### 2011

- [Potential for Bias in Case-Crossover Studies With Shared Exposures Analyzed Using SAS](<https://doi.org/10.1093/aje/kwr038>). *American Journal of Epidemiology*.
- [Bayesian adjustment for measurement error in continuous exposures in an individually matched case-control study](<https://doi.org/10.1186/1471-2288-11-67>). *BMC Medical Research Methodology*.
- [Self-Controlled Case Series Analysis With Event-Dependent Observation Periods](<https://doi.org/10.1198/jasa.2011.ap10108>). *Journal of the American Statistical Association*.
- [Future cases as present controls to adjust for exposure trend bias in case-only studies](<https://doi.org/10.1097/ede.0b013e31821d09cd>). *Epidemiology (Cambridge, Mass.)*.
- [A Weighting Approach to Causal Effects and Additive Interaction in Case-Control Studies: Marginal Structural Linear Odds Models](<https://doi.org/10.1093/aje/kwr334>). *American Journal of Epidemiology*.

### 2012

- [Causal inference in epidemiological studies with strong confounding](<https://doi.org/10.1002/sim.4469>). *Statistics in medicine*.
- [A simple unified approach for estimating natural direct and indirect effects](<https://doi.org/10.1093/aje/kwr525>). *American journal of epidemiology*.
- [A Positive Event Dependence Model for Self‐Controlled Case Series with Applications in Postmarketing Surveillance](<https://doi.org/10.1111/j.1541-0420.2012.01795.x>). *Biometrics*.

### 2013

- [Model selection in competing risks regression](<https://doi.org/10.1002/sim.5762>). *Statistics in Medicine*.
- [Using surrogate biomarkers to improve measurement error models in nutritional epidemiology](<https://doi.org/10.1002/sim.5803>). *Statistics in Medicine*.
- [Adjusted regression estimation for time-to-event data with differential measurement error](<https://doi.org/10.1093/biomet/ast007>). *Biometrika*.
- [More efficient estimators for case-cohort studies](<https://doi.org/10.1093/biomet/ast018>). *Biometrika*.
- [Testing the proportional hazards assumption in case-cohort analysis](<https://doi.org/10.1186/1471-2288-13-88>). *BMC Medical Research Methodology*.
- [Estimating and comparing time‐dependent areas under receiver operating characteristic curves for censored event times with competing risks](<https://doi.org/10.1002/sim.5958>). *Statistics in Medicine*.
- [Multiple Self-Controlled Case Series for Large-Scale Longitudinal Observational Databases](<https://doi.org/10.1111/biom.12078>). *Biometrics*.
- [Simulation from a known Cox MSM using standard parametric models for the g-formula](<https://doi.org/10.1002/sim.5994>). *Statistics in medicine*.
- [Sensitivity Analysis for Causal Inference under Unmeasured Confounding and Measurement Error Problems](<https://doi.org/10.1515/ijb-2013-0004>). *The International Journal of Biostatistics*.

### 2014

- [Concordance for prognostic models with competing risks](<https://doi.org/10.1093/biostatistics/kxt059>). *Biostatistics*.
- [To Adjust or Not to Adjust? Sensitivity Analysis of M -Bias and Butterfly-Bias](<https://doi.org/10.1515/jci-2013-0021>). *Journal of Causal Inference*.
- [Quantifying and Comparing Dynamic Predictive Accuracy of Joint Models for Longitudinal Marker and Time-to-Event in Presence of Censoring and Competing Risks](<https://doi.org/10.1111/biom.12232>). *Biometrics*.

### 2015

- [Semiparametric causal inference in matched cohort studies](<https://doi.org/10.1093/biomet/asv025>). *Biometrika*.
- [Robust Estimation of Inverse Probability Weights for Marginal Structural Models](<https://doi.org/10.1080/01621459.2014.956872>). *Journal of the American Statistical Association*.
- [Improving the efficiency of estimation in the additive hazards model for stratified case–cohort design with multiple diseases](<https://doi.org/10.1002/sim.6623>). *Statistics in Medicine*.

### 2016

- [Understanding Heterogeneity in Clinical Cohorts Using Normative Models: Beyond Case-Control Studies](<https://doi.org/10.1016/j.biopsych.2015.12.023>). *Biological Psychiatry*.
- [Sensitivity Analysis Without Assumptions](<https://doi.org/10.1097/ede.0000000000000457>). *Epidemiology*.
- [Multipollutant Measurement Error in Air Pollution Epidemiology Studies Arising from Predicting Exposures with Penalized Regression Splines](<https://doi.org/10.1111/rssc.12144>). *Journal of the Royal Statistical Society Series C (Applied Statistics)*.
- [Marginal structural cox models with case-cohort sampling](<https://doi.org/10.5705/ss.2014.015>). *Statistica Sinica*.
- [Efficient Estimation of Semiparametric Transformation Models for the Cumulative Incidence of Competing Risks](<https://doi.org/10.1111/rssb.12177>). *Journal of the Royal Statistical Society Series B (Statistical Methodology)*.
- [Doubly Robust and Efficient Estimation of Marginal Structural Models for the Hazard Function](<https://doi.org/10.1515/ijb-2015-0036>). *The International Journal of Biostatistics*.
- [On the choice of time scales in competing risks predictions](<https://doi.org/10.1093/biostatistics/kxw024>). *Biostatistics*.
- [Studying noncollapsibility of the odds ratio with marginal structural and logistic regression models](<https://doi.org/10.1177/0962280213505804>). *Statistical Methods in Medical Research*.
- [Variable selection for case-cohort studies with failure time outcome](<https://doi.org/10.1093/biomet/asw027>). *Biometrika*.

### 2017

- [Sensitivity Analysis in Observational Research: Introducing the E-Value](<https://doi.org/10.7326/m16-2607>). *Annals of Internal Medicine*.

### 2018

- [Quantile regression for competing risks analysis under case-cohort design](<https://doi.org/10.1080/00949655.2017.1419352>). *Journal of Statistical Computation and Simulation*.
- [Inverse Probability Weights for the Analysis of Polytomous Outcomes](<https://doi.org/10.1093/aje/kwy020>). *American Journal of Epidemiology*.
- [On the Analysis of Discrete Time Competing Risks Data](<https://doi.org/10.1111/biom.12881>). *Biometrics*.
- [Analysis of Longitudinal Studies With Repeated Outcome Measures: Adjusting for Time-Dependent Confounding Using Conventional Methods](<https://doi.org/10.1093/aje/kwx311>). *American journal of epidemiology*.
- [Using marginal structural models to adjust for treatment drop‐in when developing clinical prediction models](<https://doi.org/10.1002/sim.7913>). *Statistics in Medicine*.
- [Eliminating systematic bias from case-crossover designs](<https://doi.org/10.1177/0962280218797145>). *Statistical Methods in Medical Research*.

### 2019

- [On the Bias of Precision Estimation Under Separate Sampling](<https://doi.org/10.1177/1176935119860822>). *Cancer Informatics*.
- [ConvSCCS: convolutional self-controlled case series model for lagged adverse event detection](<https://doi.org/10.1093/biostatistics/kxz003>). *Biostatistics*.
- [Dynamic-DeepHit: A Deep Learning Approach for Dynamic Survival Analysis With Competing Risks Based on Longitudinal Data](<https://doi.org/10.1109/tbme.2019.2909027>). *IEEE Transactions on Biomedical Engineering*.
- [Bounding Bias Due to Selection](<https://doi.org/10.1097/ede.0000000000001032>). *Epidemiology*.
- [Adjusting for time‐varying confounders in survival analysis using structural nested cumulative survival time models](<https://doi.org/10.1111/biom.13158>). *Biometrics*.

### 2020

- [A causal framework for classical statistical estimands in failure‐time settings with competing events](<https://doi.org/10.1002/sim.8471>). *Statistics in Medicine*.
- [Residual Balancing: A Method of Constructing Weights for Marginal Structural Models](<https://doi.org/10.1017/pan.2020.2>). *Political Analysis*.
- [Stratified proportional subdistribution hazards model with covariate‐adjusted censoring weight for case‐cohort studies](<https://doi.org/10.1111/sjos.12461>). *Scandinavian Journal of Statistics*.
- [Quantitative Bias Analysis for a Misclassified Confounder: A Comparison Between Marginal Structural Models and Conditional Models for Point Treatments](<https://doi.org/10.1097/ede.0000000000001239>). *Epidemiology*.
- [Causal inference in high dimensions: A marriage between Bayesian modeling and good frequentist properties](<https://doi.org/10.1111/biom.13417>). *Biometrics*. Cited on the roadmap: [Doubly robust average treatment effect from posterior draws of the nuisance models](causal-inference-for-treatment-effects/double-robustness-of-the-bayesian-aipw-estimator.md).

### 2021

- [Deep Survival Machines: Fully Parametric Survival Regression and Representation Learning for Censored Data With Competing Risks](<https://doi.org/10.1109/jbhi.2021.3052441>). *IEEE Journal of Biomedical and Health Informatics*.
- [Simulating longitudinal data from marginal structural models using the additive hazard model](<https://doi.org/10.1002/bimj.202000040>). *Biometrical Journal*.
- [Stable inverse probability weighting estimation for longitudinal studies](<https://doi.org/10.1111/sjos.12542>). *Scandinavian Journal of Statistics*.
- [A (Flexible) Synthetic Control Method for Count Data and Other Nonnegative Outcomes](<https://doi.org/10.1097/ede.0000000000001388>). *Epidemiology (Cambridge, Mass.)*.
- [A novel weighting method to remove bias from within-subject exposure dependency in case-crossover studies](<https://doi.org/10.1186/s12874-021-01408-5>). *BMC Medical Research Methodology*.

### 2022

- [Ultra-High Dimensional Variable Selection for Doubly Robust Causal Inference](<https://doi.org/10.1111/biom.13625>). *Biometrics*. Cited on the roadmap: [Conditional ball covariance screening for confounder selection](causal-inference-and-semiparametric-estimation/conditional-ball-covariance-screening-for-confounder-selection.md).
- [Toward a Clearer Definition of Selection Bias When Estimating Causal Effects](<https://doi.org/10.1097/ede.0000000000001516>). *Epidemiology*.
- [Risk Ratio and Risk Difference Estimation in Case-cohort Studies](<https://doi.org/10.2188/jea.je20210509>). *Journal of Epidemiology*.
- [Generalized Propensity Score Approach to Causal Inference with Spatial Interference](<https://doi.org/10.1111/biom.13745>). *Biometrics*. Cited on the roadmap: [Generalized propensity score as a balancing score under spatial interference](causal-identification/generalized-propensity-score-spatial-interference.md).

### 2023

- [Additive Subdistribution Hazards Regression for Competing Risks Data in Case-Cohort Studies](<https://doi.org/10.1111/biom.13821>). *Biometrics*.
- [Variance Estimation for Logistic Regression in Case-cohort Studies](<https://doi.org/10.2188/jea.je20220251>). *Journal of Epidemiology*.
- [Inverse Probability Weighting to Estimate Exposure Effects on the Burden of Recurrent Outcomes in the Presence of Competing Events](<https://doi.org/10.1093/aje/kwad031>). *American Journal of Epidemiology*.
- [Identification and estimation of causal peer effects using double negative controls for unmeasured network confounding](<https://doi.org/10.1093/jrsssb/qkad132>). *Journal of the Royal Statistical Society Series B (Statistical Methodology)*.

### 2024

- [A marginal structural model for partial compliance in SMARTs](<https://doi.org/10.1214/21-aoas1586>). *The Annals of Applied Statistics*.
- [Doubly-Valid/Doubly-Sharp Sensitivity Analysis for Causal Inference with Unmeasured Confounding](<https://doi.org/10.1080/01621459.2024.2335588>). *Journal of the American Statistical Association*.
- [Using instruments for selection to adjust for selection bias in Mendelian randomization](<https://doi.org/10.1002/sim.10173>). *Statistics in Medicine*.
- [A scalable two-stage Bayesian approach accounting for exposure measurement error in environmental epidemiology](<https://doi.org/10.1093/biostatistics/kxae038>). *Biostatistics*.
- [Simulating Data From Marginal Structural Models for a Survival Time Outcome](<https://doi.org/10.1002/bimj.70010>). *Biometrical Journal*.
- [Biomarker-assisted reporting in nutritional epidemiology: addressing measurement error in exposure–disease associations](<https://doi.org/10.1093/biostatistics/kxaf014>). *Biostatistics*.

### 2025

- [Estimating Heterogeneous Exposure Effects in the Case-Crossover Design Using BART](<https://doi.org/10.1080/01621459.2025.2460231>). *Journal of the American Statistical Association*.

### 2026

- [Spatial causal inference in the presence of unmeasured confounding and interference](<https://doi.org/10.1214/26-aoas2174>). *The Annals of Applied Statistics*.

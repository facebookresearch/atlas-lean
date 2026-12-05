# Identifiability in pharmacokinetic models: structural, population and practical

Structural identifiability asks whether noise-free, continuously observed outputs determine the parameters of a model. The one-compartment oral concentration curve $C(t)=FDk_a(e^{-(CL/V)t}-e^{-k_at})/(V(k_a-CL/V))$, with distinct rates, is unchanged by the common scaling $(F,V,CL)\mapsto(sF,sV,sCL)$, so the curve cannot determine the scale of these three parameters, only combinations invariant under it such as $V/F$ and $CL/F$ [A common scaling of F, V and CL leaves the oral curve unchanged](pharmacokinetic-observation-models/oral-scaling-curve.md). The flip-flop transformation exchanges $k_a$ with $CL/V$ and transforms the bioavailability while leaving the curve unchanged whenever the transformed bioavailability is admissible [Flip-flop parameter transformation](pharmacokinetic-observation-models/oral-flip-flop.md). The rates are then at best locally, not globally, identifiable from the curve. Whether the sampling times in a study can separate parameters is a different, design-dependent question.

Population models add a second layer. Each subject's parameters are drawn from a population distribution, for instance log-normal with means and a covariance on the log scale, and the question becomes whether the distribution of the observed curves determines the population parameters. With a multiplicative error a bolus concentration is log-linear, $\log Y_j=\log(D/V)-kt_j+\varepsilon_j$, so between-subject variation in $\log V$ and $k$ and within-subject error all enter one linear model on the log scale [Log-linear form of a bolus concentration with multiplicative error](pharmacokinetic-observation-models/pk-log-law.md). Identifiability methods for ordinary differential equations do not apply directly to mixed-effects models; adaptations include repeated-measurement arguments, augmentation to an extended state space, and treating the moment invariants of the transfer function as functions of random variables.

Practical identifiability concerns finite, noisy and often sparse data. In nonlinear mixed-effects models the Fisher information matrix can be approximated by a Taylor expansion around the expectation of the random effects, or around simulated values with Monte Carlo integration, and its inverse predicts the standard errors that a sampling design will give. A structurally identifiable model can still have a nearly singular information matrix under a given design, so structural identifiability is necessary but not sufficient for precise estimates.

## Related results

- [Serial-sampling estimator of the area under the mean concentration curve to infinity](pharmacokinetic-observation-models/serial-sampling-estimator-of-the-area-to-infinity.md)
- [Asymptotic normality of the serial-sampling area-to-infinity estimator](pharmacokinetic-observation-models/asymptotic-normality-of-the-serial-sampling-area-to-infinity-estimator.md)

## Depends on

- [A common scaling of F, V and CL leaves the oral curve unchanged](pharmacokinetic-observation-models/oral-scaling-curve.md)
- [Flip-flop parameter transformation](pharmacokinetic-observation-models/oral-flip-flop.md)
- [Log-linear form of a bolus concentration with multiplicative error](pharmacokinetic-observation-models/pk-log-law.md)

## Sources

- [An Approach for Identifiability of Population Pharmacokinetic–Pharmacodynamic Models](<https://doi.org/10.1038/psp.2013.25>), author abstract. Distinction between structural identifiability, a property of the model structure, and deterministic identifiability, a property of the study design, for fixed- and mixed-effects pharmacokinetic models.
- [Three novel approaches to structural identifiability analysis in mixed-effects models](<https://doi.org/10.1016/j.cmpb.2016.04.024>), author abstract (Background, Methods). Identifiability techniques for ordinary differential equations are not directly applicable to mixed-effects models; repeated-measurement, augmented-system and transfer-function moment-invariant approaches extend them.
- [Further Developments of the Fisher Information Matrix in Nonlinear Mixed Effects Models with Evaluation in Population Pharmacokinetics](<https://doi.org/10.1081/bip-120019267>), author abstract. Fisher information matrix for nonlinear mixed-effects models by Taylor expansion around the expectation of the random effects or around simulated values with Monte Carlo integration, used to predict standard errors for designs.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [ON STATISTICAL POWER FOR AVERAGE BIOEQUIVALENCE TESTING UNDER REPLICATED CROSSOVER DESIGNS](<https://doi.org/10.1081/bip-120014560>). *Journal of Biopharmaceutical Statistics*.

### 2003

- [Further Developments of the Fisher Information Matrix in Nonlinear Mixed Effects Models with Evaluation in Population Pharmacokinetics](<https://doi.org/10.1081/bip-120019267>). *Journal of Biopharmaceutical Statistics*.
- [Nonparametric estimation in nonlinear mixed effects models](<https://doi.org/10.1093/biomet/90.1.1>). *Biometrika*.

### 2004

- [Power, Selection Bias and Predictive Performance of the Population Pharmacokinetic Covariate Model](<https://doi.org/10.1023/b:jopa.0000034404.86036.72>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Statistical Issues in a Modeling Approach to Assessing Bioequivalence or PK Similarity with Presence of Sparsely Sampled Subjects](<https://doi.org/10.1023/b:jopa.0000042739.44458.e0>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Maximum likelihood estimation in nonlinear mixed effects models](<https://doi.org/10.1016/j.csda.2004.07.002>). *Computational Statistics & Data Analysis*.
- [Grey-box Modelling of Pharmacokinetic /Pharmacodynamic Systems](<https://doi.org/10.1007/s10928-004-8323-8>). *Journal of Pharmacokinetics and Pharmacodynamics*.

### 2005

- [Non-Linear Mixed-Effects Models with Stochastic Differential Equations: Implementation of an Estimation Algorithm](<https://doi.org/10.1007/s10928-005-2104-x>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Evaluation by simulation of tests based on non‐linear mixed‐effects models in pharmacokinetic interaction and bioequivalence cross‐over trials](<https://doi.org/10.1002/sim.2047>). *Statistics in Medicine*.
- [Prediction Discrepancies for the Evaluation of Nonlinear Mixed-Effects Models](<https://doi.org/10.1007/s10928-005-0016-4>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Estimation of AUC from 0 to Infinity in Serial Sacrifice Designs](<https://doi.org/10.1007/s10928-005-0044-0>). *Journal of Pharmacokinetics and Pharmacodynamics*.

### 2006

- [Optimum blood sampling time windows for parameter estimation in population pharmacokinetic experiments](<https://doi.org/10.1002/sim.2512>). *Statistics in Medicine*.
- [Optimal Design for Multivariate Response Pharmacokinetic Models](<https://doi.org/10.1007/s10928-006-9009-1>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Structural Identifiability of Physiologically Based Pharmacokinetic Models](<https://doi.org/10.1007/s10928-006-9011-7>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Metrics for External Model Evaluation with an Application to the Population Pharmacokinetics of Gliclazide](<https://doi.org/10.1007/s11095-006-9067-5>). *Pharmaceutical Research*.
- [Establishing Bioequivalence in Serial Sacrifice Designs](<https://doi.org/10.1007/s10928-006-9037-x>). *Journal of Pharmacokinetics and Pharmacodynamics*.

### 2007

- [The lasso—a novel method for predictive covariate model building in nonlinear mixed effects models](<https://doi.org/10.1007/s10928-007-9057-1>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Conditional Weighted Residuals (CWRES): A Model Diagnostic for the FOCE Method](<https://doi.org/10.1007/s11095-007-9361-x>). *Pharmaceutical Research*.
- [Implementation of a transit compartment model for describing drug absorption in pharmacokinetic studies](<https://doi.org/10.1007/s10928-007-9066-0>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Sequential design approaches for bioequivalence studies with crossover designs](<https://doi.org/10.1002/pst.294>). *Pharmaceutical Statistics*.
- [Bioequivalence Approaches for Highly Variable Drugs and Drug Products](<https://doi.org/10.1007/s11095-007-9434-x>). *Pharmaceutical Research*.

### 2008

- [Extensions to the Visual Predictive Check to facilitate model performance evaluation](<https://doi.org/10.1007/s10928-007-9081-1>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Incorporating Correlation in Interindividual Variability for the Optimal Design of Multiresponse Pharmacokinetic Experiments](<https://doi.org/10.1080/10543400701697208>). *Journal of Biopharmaceutical Statistics*.
- [Pharmacokinetic parameters estimation using adaptive Bayesian P‐splines models](<https://doi.org/10.1002/pst.336>). *Pharmaceutical Statistics*.
- [Extension of the SAEM algorithm for nonlinear mixed models with 2 levels of random effects](<https://doi.org/10.1093/biostatistics/kxn020>). *Biostatistics*.
- [Likelihood based approaches to handling data below the quantification limit using NONMEM VI](<https://doi.org/10.1007/s10928-008-9094-4>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Optimisation of sampling windows design for population pharmacokinetic experiments](<https://doi.org/10.1007/s10928-008-9097-1>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Approximations of the target-mediated drug disposition model and identifiability of model parameters](<https://doi.org/10.1007/s10928-008-9102-8>). *Journal of Pharmacokinetics and Pharmacodynamics*.

### 2009

- [Fisher information matrix for nonlinear mixed effects multiple response models: Evaluation of the appropriateness of the first order linearization using a pharmacokinetic/pharmacodynamic model](<https://doi.org/10.1002/sim.3573>). *Statistics in Medicine*.
- [A Theoretical Framework for Estimation of AUCs in Complete and Incomplete Sampling Designs](<https://doi.org/10.1198/sbr.2009.0025>). *Statistics in Biopharmaceutical Research*.
- [Simultaneous optimal experimental design on dose and sample times](<https://doi.org/10.1007/s10928-009-9114-z>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Handling Data Below the Limit of Quantification in Mixed Effect Models](<https://doi.org/10.1208/s12248-009-9112-5>). *The AAPS Journal*.
- [Pharmacogenetics and population pharmacokinetics: impact of the design on three tests using the SAEM algorithm](<https://doi.org/10.1007/s10928-009-9124-x>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Importance of Shrinkage in Empirical Bayes Estimates for Diagnostics: Problems and Solutions](<https://doi.org/10.1208/s12248-009-9133-0>). *The AAPS Journal*.
- [Performance in population models for count data, part II: A new SAEM algorithm](<https://doi.org/10.1007/s10928-009-9127-7>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Evaluation of an Extended Grid Method for Estimation Using Nonparametric Distributions](<https://doi.org/10.1208/s12248-009-9138-8>). *The AAPS Journal*.
- [Non-compartmental estimation of pharmacokinetic parameters in serial sampling designs](<https://doi.org/10.1007/s10928-009-9133-9>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Bioequivalence Tests Based on Individual Estimates Using Non-compartmental or Model-Based Analyses: Evaluation of Estimates of Sample Means and Type I Error for Different Designs](<https://doi.org/10.1007/s11095-009-9980-5>). *Pharmaceutical Research*.
- [Selection between Michaelis–Menten and target-mediated drug disposition pharmacokinetic models](<https://doi.org/10.1007/s10928-009-9142-8>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Evaluation of different tests based on observations for external model evaluation of population analyses](<https://doi.org/10.1007/s10928-009-9143-7>). *Journal of Pharmacokinetics and Pharmacodynamics*.

### 2010

- [Fractional dynamics pharmacokinetics–pharmacodynamic models](<https://doi.org/10.1007/s10928-010-9159-z>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Establishing Bioequivalence in Complete and Incomplete Data Designs Using AUCs](<https://doi.org/10.1080/10543401003618835>). *Journal of Biopharmaceutical Statistics*.
- [Lumping of physiologically-based pharmacokinetic models and a mechanistic derivation of classical compartmental models](<https://doi.org/10.1007/s10928-010-9165-1>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Optimal designs for random effect models with correlated errors with applications in population pharmacokinetics](<https://doi.org/10.1214/09-aoas324>). *The Annals of Applied Statistics*.
- [Statistical evaluation of non‐profile analyses for the in vitro bioequivalence](<https://doi.org/10.1002/cem.1337>). *Journal of Chemometrics*.
- [A Geometric Characterization of Optimal Designs for Regression Models with Correlated Observations](<https://doi.org/10.1111/j.1467-9868.2010.00757.x>). *Journal of the Royal Statistical Society Series B (Statistical Methodology)*.
- [Implementation and Evaluation of the SAEM Algorithm for Longitudinal Ordered Categorical Data with an Illustration in Pharmacokinetics–Pharmacodynamics](<https://doi.org/10.1208/s12248-010-9238-5>). *The AAPS Journal*.
- [Two bootstrapping routines for obtaining imprecision estimates for nonparametric parameter distributions in nonlinear mixed effects models](<https://doi.org/10.1007/s10928-010-9177-x>). *Journal of Pharmacokinetics and Pharmacodynamics*.

### 2011

- [Prediction-Corrected Visual Predictive Checks for Diagnosing Nonlinear Mixed-Effects Models](<https://doi.org/10.1208/s12248-011-9255-z>). *The AAPS Journal*.
- [A Fast Method for Testing Covariates in Population PK/PD Models](<https://doi.org/10.1208/s12248-011-9289-2>). *The AAPS Journal*.
- [Model‐based analyses of bioequivalence crossover trials using the stochastic approximation expectation maximisation algorithm](<https://doi.org/10.1002/sim.4286>). *Statistics in Medicine*.
- [Design evaluation and optimisation in crossover pharmacokinetic studies analysed by nonlinear mixed effects models](<https://doi.org/10.1002/sim.4390>). *Statistics in Medicine*.
- [Automatic data binning for improved visual diagnosis of pharmacometric models](<https://doi.org/10.1007/s10928-011-9223-3>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Evaluation of the Pre-Posterior Distribution of Optimized Sampling Times for the Design of Pharmacokinetic Studies](<https://doi.org/10.1080/10543406.2010.500065>). *Journal of Biopharmaceutical Statistics*.

### 2012

- [Maximum likelihood estimation in discrete mixed hidden Markov models using the SAEM algorithm](<https://doi.org/10.1016/j.csda.2011.12.017>). *Computational Statistics & Data Analysis*.
- [Adaptive Optimal Design for Bridging Studies with an Application to Population Pharmacokinetic Studies](<https://doi.org/10.1007/s11095-011-0659-3>). *Pharmaceutical Research*.
- [A general method to determine sampling windows for nonlinear mixed effects models with an application to population pharmacokinetic studies](<https://doi.org/10.1002/pst.1509>). *Pharmaceutical Statistics*.

### 2013

- [Coupling the SAEM algorithm and the extended Kalman filter for maximum likelihood estimation in mixed-effects diffusion models](<https://doi.org/10.4310/sii.2013.v6.n4.a10>). *Statistics and Its Interface*.
- [Two general methods for population pharmacokinetic modeling: non-parametric adaptive grid and non-parametric Bayesian](<https://doi.org/10.1007/s10928-013-9302-8>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Statistical considerations in bioequivalence of two area under the concentration–time curves obtained from serial sampling data](<https://doi.org/10.1080/02664763.2013.780234>). *Journal of Applied Statistics*.
- [Cross-validation for nonlinear mixed effects models](<https://doi.org/10.1007/s10928-013-9313-5>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Sequential Bioequivalence Trial Designs with Increased Power and Controlled Type I Error Rates](<https://doi.org/10.1208/s12248-013-9475-5>). *The AAPS Journal*.
- [An improved SAEM algorithm for maximum likelihood estimation in mixtures of non linear mixed effects models](<https://doi.org/10.1007/s11222-013-9396-2>). *Statistics and Computing*.
- [An Approach for Identifiability of Population Pharmacokinetic–Pharmacodynamic Models](<https://doi.org/10.1038/psp.2013.25>). *CPT Pharmacometrics & Systems Pharmacology*.
- [A general model-based design of experiments approach to achieve practical identifiability of pharmacokinetic and pharmacodynamic models](<https://doi.org/10.1007/s10928-013-9321-5>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Model‐based dose finding under model uncertainty using general parametric models](<https://doi.org/10.1002/sim.6052>). *Statistics in Medicine*.
- [Evaluation of bootstrap methods for estimating uncertainty of parameters in nonlinear mixed-effects models: a simulation study in population pharmacokinetics](<https://doi.org/10.1007/s10928-013-9343-z>). *Journal of Pharmacokinetics and Pharmacodynamics*.

### 2014

- [A note on BIC in mixed-effects models](<https://doi.org/10.1214/14-ejs890>). *Electronic Journal of Statistics*.
- [Parameter Estimation of Population Pharmacokinetic Models with Stochastic Differential Equations: Implementation of an Estimation Algorithm](<https://doi.org/10.1155/2014/836518>). *Journal of Probability and Statistics*.
- [Evaluation of the Fisher information matrix in nonlinear mixed effect models using adaptive Gaussian quadrature](<https://doi.org/10.1016/j.csda.2014.06.011>). *Computational Statistics & Data Analysis*.

### 2015

- [Mixed Effects Modeling Using Stochastic Differential Equations: Illustrated by Pharmacokinetic Data of Nicotinic Acid in Obese Zucker Rats](<https://doi.org/10.1208/s12248-015-9718-8>). *The AAPS Journal*.
- [Two‐stage designs for cross‐over bioequivalence trials](<https://doi.org/10.1002/sim.6487>). *Statistics in Medicine*.
- [What do we mean by identifiability in mixed effects models?](<https://doi.org/10.1007/s10928-015-9459-4>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [A strategy for residual error modeling incorporating scedasticity of variance and distribution shape](<https://doi.org/10.1007/s10928-015-9460-y>). *Journal of Pharmacokinetics and Pharmacodynamics*.

### 2016

- [Three novel approaches to structural identifiability analysis in mixed-effects models](<https://doi.org/10.1016/j.cmpb.2016.04.024>). *Computer Methods and Programs in Biomedicine*.
- [An MCMC method for the evaluation of the Fisher information matrix for non-linear mixed effect models](<https://doi.org/10.1093/biostatistics/kxw020>). *Biostatistics*.
- [Inflation of Type I Error in the Evaluation of Scaled Average Bioequivalence, and a Method for its Control](<https://doi.org/10.1007/s11095-016-2006-1>). *Pharmaceutical Research*.
- [Improving the estimation of parameter uncertainty distributions in nonlinear mixed effects models using sampling importance resampling](<https://doi.org/10.1007/s10928-016-9487-8>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [A new method for evaluation of the Fisher information matrix for discrete mixed effect models using Monte Carlo sampling and adaptive Gaussian quadrature](<https://doi.org/10.1016/j.csda.2016.10.011>). *Computational Statistics & Data Analysis*.

### 2017

- [The effect of using a robust optimality criterion in model based adaptive optimization](<https://doi.org/10.1007/s10928-017-9521-5>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Extending existing structural identifiability analysis methods to mixed-effects models](<https://doi.org/10.1016/j.mbs.2017.10.009>). *Mathematical Biosciences*.

### 2018

- [Controlling the type I error rate in two‐stage sequential adaptive designs when testing for average bioequivalence](<https://doi.org/10.1002/sim.7614>). *Statistics in Medicine*.
- [Nonlinear mixed-effects models with scale mixture of skew-normal distributions](<https://doi.org/10.1080/02664763.2018.1557122>). *Journal of Applied Statistics*.

### 2019

- [Model-Based Conditional Weighted Residuals Analysis for Structural Model Assessment](<https://doi.org/10.1208/s12248-019-0305-2>). *The AAPS Journal*.

### 2020

- [Assessing parameter uncertainty in small-n pharmacometric analyses: value of the log-likelihood profiling-based sampling importance resampling (LLP-SIR) technique](<https://doi.org/10.1007/s10928-020-09682-4>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Efficient model-based bioequivalence testing](<https://doi.org/10.1093/biostatistics/kxaa026>). *Biostatistics*.
- [New Model–Based Bioequivalence Statistical Approaches for Pharmacokinetic Studies with Sparse Sampling](<https://doi.org/10.1208/s12248-020-00507-3>). *The AAPS Journal*.

### 2021

- [A novel method based on unbiased correlations tests for covariate selection in nonlinear mixed effects models: The COSSAC approach](<https://doi.org/10.1002/psp4.12612>). *CPT Pharmacometrics & Systems Pharmacology*.
- [Numerical simulation of a two‐compartmental fractional model in pharmacokinetics and parameters estimation](<https://doi.org/10.1002/mma.7511>). *Mathematical Methods in the Applied Sciences*.
- [Assessing the role of initial conditions in the local structural identifiability of large dynamic models](<https://doi.org/10.1038/s41598-021-96293-9>). *Scientific Reports*.
- [Population pharmacokinetic model selection assisted by machine learning](<https://doi.org/10.1007/s10928-021-09793-6>). *Journal of Pharmacokinetics and Pharmacodynamics*.

### 2022

- [A quantitative approach to the choice of number of samples for percentile estimation in bootstrap and visual predictive check analyses](<https://doi.org/10.1002/psp4.12790>). *CPT Pharmacometrics & Systems Pharmacology*.
- [Deep compartment models: A deep learning approach for the reliable prediction of time‐series data in pharmacokinetic modeling](<https://doi.org/10.1002/psp4.12808>). *CPT Pharmacometrics & Systems Pharmacology*.
- [Efficient and relevant stepwise covariate model building for pharmacometrics](<https://doi.org/10.1002/psp4.12838>). *CPT Pharmacometrics & Systems Pharmacology*.

### 2023

- [Implementation of non-linear mixed effects models defined by fractional differential equations](<https://doi.org/10.1007/s10928-023-09851-1>). *Journal of Pharmacokinetics and Pharmacodynamics*.
- [Low-dimensional neural ODEs and their application in pharmacokinetics](<https://doi.org/10.1007/s10928-023-09886-4>). *Journal of Pharmacokinetics and Pharmacodynamics*.

### 2024

- [Model‐based bioequivalence approach for sparse pharmacokinetic bioequivalence studies: Model selection or model averaging?](<https://doi.org/10.1002/sim.10088>). *Statistics in Medicine*.
- [Development and comparison of model‐integrated evidence approaches for bioequivalence studies with pharmacokinetic end points](<https://doi.org/10.1002/psp4.13216>). *CPT Pharmacometrics & Systems Pharmacology*.

### 2025

- [A Pragmatic Approach to Handling Censored Data Below the Lower Limit of Quantification in Pharmacokinetic Modeling](<https://doi.org/10.1002/psp4.70015>). *CPT Pharmacometrics & Systems Pharmacology*.
- [The Reference-Corrected Visual Predictive Check: A More Intuitive Diagnostic for Non-Linear Mixed Effects Models](<https://doi.org/10.1208/s12248-025-01065-2>). *The AAPS Journal*.

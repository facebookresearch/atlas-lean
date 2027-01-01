# Generalization of trained finite-width neural networks with feature learning

This node records a research direction: prove nonvacuous generalization guarantees for neural networks of finite width trained by a gradient method, in a regime where the learned features change during training.

## What would settle it

Fix the architecture, initialization, optimizer, step sizes, data distribution family and finite training and sample budgets. Then prove a nonvacuous bound on the population risk of the network actually produced by the training trajectory, in a regime that allows feature learning. Universal approximation, or the existence of a good weight vector, does not show that training reaches it.

## Status

No cited source poses this question in the form above; it is a research direction motivated by the cited results. This page does not certify the status or novelty of any particular formulation.

Suh and Cheng review excess-risk results for neural networks and note that results built on explicit network constructions apply only to the global minimizer of a highly nonconvex landscape, which motivates their review of training dynamics.

This page records a research direction and asserts no theorem or present-status certification.

## Expansion

- For a specific XOR detection distribution family, Brutzkus and Globerson prove a [zero test error guarantee for a trained convolutional network](xor-detection-zero-test-error.md) using one example per class. The confidence bound depends on the two class-conditional diversity probabilities. This is a case study, not a resolution of the broader research direction. See A. Brutzkus and A. Globerson, [*Why do Larger Models Generalize Better? A Theoretical Perspective via the XOR Problem*](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b.pdf), ICML 2019, PMLR 97, §§6.1 and 6.3, Theorems 6.3 and 6.5 (large-network guarantee), and [supplement](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b-supp.pdf), §G, first two sentences.

## Sources

- N. Suh and G. Cheng, "A survey on statistical theory of deep learning: approximation, training dynamics, and generative models", preprint version 3, abstract. <https://arxiv.org/abs/2401.07187>

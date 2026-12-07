/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.OperationsResearch.Inventory.LostSales

@[expose] public section

namespace WantedExt.Economics.LostSalesPipelineBalanceWanted

/-- **Inventory balance with lost sales and a replenishment pipeline**: each period
receives `Inventory.receipt`, places a nonnegative order, then serves nonnegative demand.
Receipts use the initial pipeline before lead time `L` and order `t - L` thereafter;
at `L = 0` the current order is received before demand. `Inventory.pipelineTotal`
includes all outstanding deliveries, including those remaining at the horizon.

Backlogging uses the real net-stock trace `Inventory.stockTrace`, with on-hand stock
`Inventory.onHand` and backlog `Inventory.backlog`. Lost sales uses real initial stock
`initial` and a real stock trace: only availability after receipt must be nonnegative.
Sales are the minimum of availability and demand, next stock is availability minus
sales, and lost demand is demand minus sales. The hypotheses defining this alternative
are scoped separately from the backlogging balances.

After `T` periods, initial stock plus receipts equals final stock plus demand
(backlogging) or sales (lost sales). Stock plus the outstanding pipeline changes each
period by order minus demand or sales, respectively.

Source: ATLAS wiki, "Inventory balance with lost sales and a replenishment pipeline"
(derived on the page from its definitions and linked results; no external source is
followed). -/
public theorem_wanted lostSalesPipelineBalance
    (L T : ℕ) (initPipe : Fin L → NNReal) (order demand : ℕ → NNReal)
    (I0 initial : ℝ) :
    (Inventory.stockTrace I0 L initPipe order demand T
      = I0 + ∑ t ∈ Finset.range T, (Inventory.receipt L initPipe order t : ℝ)
        - ∑ t ∈ Finset.range T, (demand t : ℝ))
    ∧ (∀ t : ℕ, Inventory.stockTrace I0 L initPipe order demand (t + 1)
        + Inventory.pipelineTotal L initPipe order (t + 1)
        = Inventory.stockTrace I0 L initPipe order demand t
          + Inventory.pipelineTotal L initPipe order t
          + ((order t : ℝ) - (demand t : ℝ)))
    ∧ ∀ (stock sales lostDemand : ℕ → ℝ)
        (h_initial : stock 0 = initial)
        (h_available : ∀ t : ℕ, 0 ≤ stock t + (Inventory.receipt L initPipe order t : ℝ))
        (h_sales : ∀ t : ℕ,
          sales t = min (stock t + (Inventory.receipt L initPipe order t : ℝ)) (demand t : ℝ))
        (h_step : ∀ t : ℕ,
          stock (t + 1) = stock t + (Inventory.receipt L initPipe order t : ℝ) - sales t)
        (h_lostDemand : ∀ t : ℕ, lostDemand t = (demand t : ℝ) - sales t),
        (initial + ∑ t ∈ Finset.range T, (Inventory.receipt L initPipe order t : ℝ)
          = stock T + ∑ t ∈ Finset.range T, sales t)
        ∧ ∀ t : ℕ, stock (t + 1) + Inventory.pipelineTotal L initPipe order (t + 1)
          = stock t + Inventory.pipelineTotal L initPipe order t
            + ((order t : ℝ) - sales t)

end WantedExt.Economics.LostSalesPipelineBalanceWanted

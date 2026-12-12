# Sub step eq mul Vec

For any solution of the fine system, one two-grid iteration propagates its error
by `errorMatrix`. The algebraic identity needs only the fine equation; invertibility
of the coarse matrix is needed to interpret its inverse as an exact solve.
